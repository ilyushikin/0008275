import { generate } from "@babel/generator";
import { parse } from "@babel/parser";
import { applyMacroOpcodes } from "./transforms/runtime/macroOpcodes.js";
import { applyMicroOpcodes } from "./transforms/runtime/microOpcodes.js";
import { applyInteralVariablesToRuntime } from "./transforms/runtime/internalVariables.js";
import { applyShuffleOpcodes } from "./transforms/runtime/shuffleOpcodes.js";
import { applyMinify } from "./transforms/runtime/minify.js";
import { applySpecializedOpcodes } from "./transforms/runtime/specializedOpcodes.js";
import { applyAliasedOpcodes } from "./transforms/runtime/aliasedOpcodes.js";
export async function obfuscateRuntime(runtime, bytecode, options, compiler, generateBytecodeComment) {
  let ast;
  try {
    ast = parse(runtime, {
      sourceType: "unambiguous"
    });
  } catch (error) {
    throw new Error("VM-Runtime final parsing failed", {
      cause: error
    });
  }

  // Specialized opcode cases must be applied BEFORE shuffleOpcodes
  if (options.specializedOpcodes) {
    applySpecializedOpcodes(ast, compiler);
  }
  if (options.microOpcodes) {
    applyInteralVariablesToRuntime(ast, compiler);
  }

  // Micro opcode cases must be applied BEFORE shuffleOpcodes
  if (options.microOpcodes && Object.keys(compiler.MICRO_OPS).length > 0) {
    applyMicroOpcodes(ast, compiler);
  }

  // Macro opcode cases must be applied BEFORE shuffleOpcodes
  if (options.macroOpcodes && Object.keys(compiler.MACRO_OPS).length > 0) {
    applyMacroOpcodes(ast, compiler);
  }

  // Aliased opcode cases must be applied BEFORE shuffleOpcodes
  if (options.aliasedOpcodes) {
    applyAliasedOpcodes(ast, compiler);
  }

  // Shuffle opcode handle order
  if (options.shuffleOpcodes) {
    applyShuffleOpcodes(ast);
  }
  let generated;
  try {
    generated = generate(ast).code;
  } catch (error) {
    throw new Error("VM-Runtime final generation failed", {
      cause: error
    });
  }

  // Add comment here for more accurate opcode names
  generated = generateBytecodeComment() + "\n" + generated;

  // Minify code?
  if (options.minify) {
    try {
      generated = await applyMinify(generated);
    } catch (error) {
      throw new Error("VM-Runtime final minification failed", {
        cause: error
      });
    }
  }
  return generated;
}