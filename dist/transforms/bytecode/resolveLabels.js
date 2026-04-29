// --- Label IR ---
// During compilation, jump targets are symbolic labels instead of hard-coded
// PC numbers.  Two IR "pseudo operands" carry the label information:
//
//   defineLabel operand  : [null, {type:"defineLabel", label:"FN_ENTRY_1"}]
//     Marks a position in the bytecode array.
//     resolveLabels() strips these out entirely.
//
//   label ref operand      : [OP.JUMP, {type:"label", label:"FN_ENTRY_1"}]
//     Used as the operand of any jump instruction. resolveLabels() replaces
//     it with the integer PC that the corresponding defineLabel resolves to.
//
// The output bytecode is still a nested array of instructions.
// Flattening (one u16 slot per op, one per operand) happens in the Serializer.
// PC values computed here reflect the FLAT slot index so that jump targets,
// startPc, and LOAD_INT label operands are all correct after flattening.

import { SOURCE_NODE_SYM } from "../../compiler.js";

// Resolve symbolic labels to absolute flat-PC indices within a bytecode array.
// defineLabel pseudo-instructions are stripped; label-ref operands become ints.
// Each instruction [op, ...operands] occupies (1 + operands.length) flat slots,
// so realPc advances by instr.length for every non-pseudo instruction.
export function resolveLabels(bc, compiler) {
  // Pass 1 – walk the array and record each label's flat PC, counting
  // real instructions by their full flat width (1 op + N operands).
  const labelToPc = new Map();
  let realPc = 0;
  for (const instr of bc) {
    const op = instr[0];
    const operand = instr[1];
    if (op === null && operand !== null && typeof operand === "object" && operand.type === "defineLabel") {
      labelToPc.set(operand.label, realPc);
      continue;
    }
    if (op === null) continue; // "null" opcodes are never emitted

    // Each instruction occupies 1 slot for the opcode + 1 per operand.
    // IMPORTANT: 'placeholder' operands are not counted
    realPc += instr.filter(x => x?.placeholder !== true).length;
  }

  // Pass 2 – build the resolved instruction list.
  // Label refs may appear at any operand position, so scan all of them.
  const resolved = [];
  for (const instr of bc) {
    const [op, ...operands] = instr;

    // Replace label-ref and encodedLabel operands with resolved flat PCs.
    // encodedLabel applies an encoding to the PC before emission so that raw
    // jump targets are hidden; the dispatcher block reverses it at runtime.
    // To change the encoding scheme, update both here and in jumpDispatcher.ts.
    const newOperands = operands.map(operand => {
      if (operand === undefined || operand === null || typeof operand !== "object") return operand;
      const type = operand.type;
      if (type === "label") {
        const pc = labelToPc.get(operand.label);
        if (pc === undefined) throw new Error(`Undefined label: ${operand.label}`);
        let resolvedValue = pc + (operand.offset ?? 0);
        if (operand.transform) {
          resolvedValue = operand.transform(resolvedValue);
        }
        const newOperand = {
          type: "number",
          resolvedValue: resolvedValue
        };
        return Object.assign(operand, newOperand);
      }
      return operand;
    });
    const newInstr = [op, ...newOperands];
    newInstr[SOURCE_NODE_SYM] = instr[SOURCE_NODE_SYM];

    // Pseudo-op "defineLabel"s are kept within this bytecode as the Serializer is responsible for dropping it, and its useful information for comment generation
    resolved.push(newInstr);
  }

  // Patch each function descriptor's startPc now that labels are resolved.
  for (const desc of compiler.fnDescriptors) {
    desc.startPc = labelToPc.get(desc.startLabel) ?? labelToPc.get(desc.entryLabel);
  }
  return {
    bytecode: resolved
  };
}