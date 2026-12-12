//! The text format of relational certificates and its conversion to and from the Lean
//! `Rel.Cert` terms (docs/specification/equivalence.md).
//!
//! ```text
//! nocompiler-rel cert convert --to text CERT.lean   # a Lean `Cert` term (as `Cert.toLean` prints it) as text
//! nocompiler-rel cert convert --to lean cert.txt    # text as a Lean `Cert` term
//! ```
//!
//! The text is what a person or a language model edits when inference fails. Nothing in it is
//! trusted: the checker decides, the kernel re-checks.
//!
//! The notation:
//!
//! ```text
//! # comments
//! outs a0                    result registers (default: prove's --outs)
//! zone 16                    stack bytes below the entry sp not compared
//! pre  a1 <u 2**61           an entry fact (over the entry registers)
//! sep  a0, 8*a2, a1, 64      two byte ranges [a0, a0+8*a2) and [a1, a1+64) that do not overlap
//!                            (or wrap): an entry fact, so a precondition of the theorem;
//!                            loads then pass stores the ranges show they miss
//! cut L .LBB0_1 R .LBB0_1    a cut: the left and right program points, each a label of its
//!                            file (.Lxxx or a symbol), label+offset, or an address (0x...)
//!   k 1 1                    visits that end a segment on each side (default 1 1)
//!   vars k s                 the cut's variables (names; v43 is variable 43)
//!   mem 1                    the common or left memory variable (default: the cut's index + 1)
//!   mem-r 2                  optional separate right memory variable
//!   L a0 = a0 + 8*a1 - 8*k   left register a0 at the cut (a0 alone: its entry value)
//!   L free t0 t1             left registers whose values do not matter at the cut (any other
//!                            register not given holds its entry value, which is checked)
//!   R a3 = s
//!   fact k != 0              a fact at the cut (proved on arrival, assumed after); the `pre`
//!                            facts are facts of every cut too
//!   slot L sp - 8 8 = s      a left stack slot: address, width, value
//!   uni L L.a0 & 7 == 0      a unary fact of the left side (L.a0: register a0 at the cut),
//!                            justified by the type at the point, not proved inductive
//!   flags baseR retL ...     baseR baseC retL nostepL nostepR
//!   carry v1000 = a0         a ghost variable's value from the previous node
//! ```
//!
//! Expressions: integers (decimal, 0x.., 2**k, negative), registers by ABI name (entry values),
//! L.reg / R.reg (registers at the cut, in unary facts), variables, + - * & | ^ ~, comparisons
//! == != <u <=u >u >=u <s <=s >s >=s, ! && || for conditions, and functions for the other
//! operations: sll(x, y) srl sra slt sltu min max minu maxu mulh mulhu div divu rem remu andn orn
//! xnor rol ror sh1add sh2add sh3add, addw(x, y) subw ... (32-bit), slli(x, n) srli srai rori,
//! slliw(x, n) ..., clz(x) ctz cpop sextb sexth zexth rev8 orcb, ld(M1, addr) lw(...) ...,
//! st8(M, addr, v), b2w(c), ite(c, x, y), M0 (entry memory), M1 ... (memory variables).

mod ast;
mod formatter;
mod lean;
mod parser;
mod registers;
mod reorder;

pub use ast::*;
pub use formatter::*;
pub use lean::*;
pub use parser::*;
pub use registers::*;
pub(crate) use reorder::*;
use std::collections::BTreeMap;

#[cfg(test)]
mod tests;
