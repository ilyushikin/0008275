export function concealConstants(bytecode, compiler) {
  const newBytecode = [];
  for (const instr of bytecode) {
    const [op, ...operands] = instr;
    const hasContant = operands.some(o => o !== undefined && o !== null && typeof o === "object" && o.type === "constant");
    if (!hasContant) {
      newBytecode.push(instr);
      continue;
    }
    const newOperands = [];
    for (const operand of operands) {
      if (operand?.type === "constant") {
        const tsOperand = operand;
        newOperands.push(operand);
        newOperands.push({
          type: "constant",
          value: tsOperand.value,
          key: true
        });
      } else {
        newOperands.push(operand);
      }
    }
    instr.length = 0;
    instr.push(op, ...newOperands);
    newBytecode.push(instr);
  }
  return {
    bytecode: newBytecode
  };
}