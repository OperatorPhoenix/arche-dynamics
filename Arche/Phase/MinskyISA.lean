import Mathlib

/-!
# Unbounded 2-Counter Minsky Register Machine ISA (`Arche.Phase.MinskyISA`)

Verbatim pure-Mathlib lift of `r59_MinskyInstr`, `r59_MinskyCfg`, `r59_minskyStep`, and
`r59_minskyIter` from canonical `OneLawSteeringFoundationsPart14`.
-/

set_option autoImplicit false

namespace Arche.Phase.MinskyISA

/-- Instruction set of a universal 2-Counter Minsky Register Machine (`HALT`, `INC`, `DEC_JZ`). -/
inductive r59_MinskyInstr (P : ℕ) : Type
  | halt : r59_MinskyInstr P
  | inc (c : Bool) (q_next : Fin P) : r59_MinskyInstr P
  | decJz (c : Bool) (q_nz q_z : Fin P) : r59_MinskyInstr P
  deriving DecidableEq, Repr

/-- Instantaneous configuration `(pc, c0, c1)` of a 2-Counter Minsky Machine. -/
structure r59_MinskyCfg (P : ℕ) where
  pc : Fin P
  c0 : ℕ
  c1 : ℕ
  deriving DecidableEq, Repr

/-- Single unbounded mathematical step of a 2-Counter Minsky Machine. -/
def r59_minskyStep {P : ℕ} (prog : Fin P → r59_MinskyInstr P) (cfg : r59_MinskyCfg P) :
    r59_MinskyCfg P :=
  match prog cfg.pc with
  | .halt => cfg
  | .inc false qn => ⟨qn, cfg.c0 + 1, cfg.c1⟩
  | .inc true  qn => ⟨qn, cfg.c0, cfg.c1 + 1⟩
  | .decJz false qnz qz =>
    if 0 < cfg.c0 then ⟨qnz, cfg.c0 - 1, cfg.c1⟩ else ⟨qz, 0, cfg.c1⟩
  | .decJz true  qnz qz =>
    if 0 < cfg.c1 then ⟨qnz, cfg.c0, cfg.c1 - 1⟩ else ⟨qz, cfg.c0, 0⟩

/-- `t`-step unbounded Minsky trajectory. -/
def r59_minskyIter {P : ℕ} (prog : Fin P → r59_MinskyInstr P) (cfg0 : r59_MinskyCfg P) :
    ℕ → r59_MinskyCfg P
  | 0 => cfg0
  | t + 1 => r59_minskyStep prog (r59_minskyIter prog cfg0 t)

end Arche.Phase.MinskyISA
