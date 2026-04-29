// Bytecode supports both real instructions and IR pseudo-instructions
// Real instruction: [OP.ADD, 5]  or multi-operand: [OP.MAKE_CLOSURE, labelRef, 2, 3, 0]
// IR instruction: [null, { type: "defineLabel", label: "FN_ENTRY_1" }]

// IR instructions are used to hold symbolic information during compilation
// All "null" instructions are dropped before assembly time.
// Instructions may carry any number of operands; the flat output serializes
// each operand as a separate u16 slot in the bytecode array.
// A virtual register reference emitted by the compiler.
// fnId identifies which function's register file this belongs to.
// resolveRegisters() replaces these with concrete slot indices (type:"number").

// A placeholder for a function's concrete regCount, emitted in MAKE_CLOSURE.
// resolveRegisters() fills resolvedValue once it knows the concrete slot count.

// IR pseudo-instruction that marks the end of a register's live range.
// Emitted as [null, FreeRegOperand] so it is dropped before final assembly.
//
// NOTE: resolveRegisters() already computes correct lastUse from the last real
// operand appearance, so freeReg is EXTRANEOUS for any programmatically generated
// IR — the scanner will find the tightest possible range without it.
// It is only useful when a register has a late syntactic appearance that does
// NOT reflect its true logical end-of-life (e.g. a read emitted purely for
// side-effects long after the value is logically dead). No current pass in this
// codebase emits freeReg; it is kept as an extension point only.

export function constantOperand(value) {
  return {
    type: "constant",
    value: value
  };
}
export function registerOperand(id, fnId, metadata = {}) {
  return {
    type: "register",
    id,
    fnId,
    ...metadata
  };
}
export function fnRegCountOperand(fnId) {
  return {
    type: "fnRegCount",
    fnId
  };
}
export function freeRegOperand(reg) {
  const op = {
    type: "freeReg",
    fnId: reg.fnId,
    id: reg.id
  };
  if (reg.kind !== undefined) op.kind = reg.kind;
  if (reg.scopeId !== undefined) op.scopeId = reg.scopeId;
  return op;
}