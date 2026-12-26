import Link.Image
import RegScript.Zstd.Build.Stores

/-! The table occupies four bytes per state. The builder's only local
    array contains one two-byte counter per symbol. -/
namespace RegScript.RV64.SailProof.ZstdOp.Build

open Zstd.BuildFse

noncomputable section

def sp (w : Registers) := w 2 - 112
def counters (w : Registers) := sp w + 6
def sym (w : Registers) (i : Nat) := w 10 + 4 * i + 2

structure Frame (domain : Nat → Prop) (w : Registers) (log : Nat) (freq : List Int) : Prop where
  valid : Valid log freq
  depth : w 11 = log
  count : w 13 = freq.length
  room : 112 ≤ w 2
  top : w 2 < 2^64
  stack : Mapped domain 112 (sp w)
  table : Mapped domain (4 * 2^log) (w 10)
  dest : w 10 + 4 * 2^log + 3 < 2^64
  input : Mapped domain (2 * freq.length) (w 12)
  src : w 12 + 2 * freq.length < 2^64
  tableStack : w 10 + 4 * 2^log ≤ sp w ∨ w 2 ≤ w 10
  inputStack : w 12 + 2 * freq.length ≤ sp w ∨ w 2 ≤ w 12
  separate : w 12 + 2 * freq.length ≤ w 10 ∨ w 10 + 4 * 2^log ≤ w 12

def encoded (f : Int) := if f = -1 then 65535 else f.toNat

def Frequencies (w : Registers) (m : RAM) (freq : List Int) :=
  ∀ i f, freq[i]? = some f → readLE m 2 (w 12 + 2 * i) = encoded f

def Counters (w : Registers) (m : RAM) (next : Array Nat) :=
  ∀ i x, next[i]? = some x → readLE m 2 (counters w + 2 * i) = x

def Symbols (w : Registers) (m : RAM) (offset : Nat) (symbols : List Nat) :=
  ∀ i x, symbols[i]? = some x → readLE m 1 (sym w (offset + i)) = x

def Outside (w : Registers) (log : Nat) (m a : RAM) :=
  ∀ i, (i < sp w ∨ w 2 ≤ i) → (i < w 10 ∨ w 10 + 4 * 2^log ≤ i) → a i = m i

structure Fixed (w t : Registers) (log : Nat) : Prop where
  kept : Preserved (put w 2 (sp w)) t
  table : t 10 = w 10
  depth : t 11 = log
  input : t 12 = w 12
  count : t 13 = w 13
  size : t 14 = 2^log

variable {domain : Nat → Prop} {w t : Registers} {log : Nat} {freq : List Int}

theorem Frame.stackTop (h : Frame domain w log freq) : sp w+112 = w 2 := Nat.sub_add_cancel h.room

theorem Frame.limit (h : Frame domain w log freq) : 2^log ≤ 512 :=
  Nat.pow_le_pow_right (by decide : 0 < 2) h.valid.hi

theorem Frame.nonempty (h : Frame domain w log freq) : 0 < freq.length := by
  have := h.valid.active
  have := List.length_filter_le (fun f : Int => f != 0) freq
  omega

theorem Fixed.stack (p : Fixed w t log) : t 2 = sp w := p.kept 2 rfl

end

run_cmd auditExecution (allowPlatform := true)

end RegScript.RV64.SailProof.ZstdOp.Build
