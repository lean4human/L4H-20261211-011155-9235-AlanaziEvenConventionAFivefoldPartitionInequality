/-
Kaan Basmacı, Complete Resolution of the Remaining Section 10 Conjectures
on Parity Bias in Integer Partitions, lean_10_3a.
https://zenodo.org/records/24783514
Adapted for Lean 4.35.0 and the Lean4Human verifier. Header and comments
updated. The archive licenses the paper and documentation under CC BY 4.0
and the Lean verification code under the MIT License.

MIT License
Copyright (c) 2026 Kaan Basmacı

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

/-!
# Definitions for Conjecture 10.3, Part (a) (Convention (A), even `n = 2*m ≥ 2`)

Reference: Alanazi, Kalita, Mahanta, Saikia, arXiv:2611.38934v1, Conjecture 10.3(a).
Pure Lean 4 core only (no Mathlib).

* `Q_eu^od(n)`: non-unitary partitions of `n` (all parts `≥ 2`), distinct odd parts,
  unrestricted even parts, every odd part larger than every even part.
* `Q_od^{eu,(A)}(n)`: non-unitary partitions of `n` (all parts `≥ 2`), distinct odd parts,
  **at least one odd part**, unrestricted even parts, every even part larger than every odd part.
-/

/-- `l` is a partition of `n`: weakly decreasing, all parts `≥ 1`, and sum `n`. -/
def IsPartition (n : Nat) (l : List Nat) : Prop :=
  l.Pairwise (· ≥ ·) ∧ (∀ x ∈ l, x ≥ 1) ∧ l.sum = n

/-- `Q_eu^od(n)`: non-unitary, distinct odd parts, every odd part larger than every even part. -/
def IsQ_eu_od (n : Nat) (l : List Nat) : Prop :=
  IsPartition n l ∧ (∀ x ∈ l, x ≥ 2) ∧
  (l.filter (fun x => x % 2 == 1)).Pairwise (· > ·) ∧
  (∀ o ∈ l, o % 2 = 1 → ∀ e ∈ l, e % 2 = 0 → o > e)

/-- `Q_od^{eu,(A)}(n)`: non-unitary, distinct odd parts, at least one odd part,
every even part larger than every odd part. -/
def IsQ_od_eu_A (n : Nat) (l : List Nat) : Prop :=
  IsPartition n l ∧ (∀ x ∈ l, x ≥ 2) ∧
  (l.filter (fun x => x % 2 == 1)).Pairwise (· > ·) ∧
  (∀ e ∈ l, e % 2 = 0 → ∀ o ∈ l, o % 2 = 1 → e > o) ∧
  (∃ o ∈ l, o % 2 = 1)

instance (n : Nat) : DecidablePred (IsPartition n) := fun l => by
  unfold IsPartition; infer_instance

instance (n : Nat) : DecidablePred (IsQ_eu_od n) := fun l => by
  unfold IsQ_eu_od; infer_instance

instance (n : Nat) : DecidablePred (IsQ_od_eu_A n) := fun l => by
  unfold IsQ_od_eu_A; infer_instance

/-- `partsLE n k`: all partitions of `n` whose parts are all `≤ k`. -/
def partsLE : Nat → Nat → List (List Nat)
  | 0, _ => [[]]
  | n + 1, k => (List.range (min k (n + 1))).flatMap
      (fun i => (partsLE (n - i) (i + 1)).map (fun l => (i + 1) :: l))
termination_by n => n
decreasing_by omega

/-- All partitions of `n`. -/
def allPartitions (n : Nat) : List (List Nat) := partsLE n n

/-- The finite list of all elements of `Q_eu^od(n)`. -/
def Q_eu_od_list (n : Nat) : List (List Nat) :=
  (allPartitions n).filter (fun l => decide (IsQ_eu_od n l))

/-- The finite list of all elements of `Q_od^{eu,(A)}(n)`. -/
def Q_od_eu_A_list (n : Nat) : List (List Nat) :=
  (allPartitions n).filter (fun l => decide (IsQ_od_eu_A n l))

/-- Ones-free partitions of `m` in weakly increasing order. -/
def P_ge2_inc (m : Nat) : List (List Nat) :=
  ((allPartitions m).filter (fun l => decide (∀ x ∈ l, x ≥ 2))).map List.reverse

/-! ## Correctness of enumerators -/

theorem mem_partsLE (n k : Nat) (l : List Nat) :
    l ∈ partsLE n k ↔ l.Pairwise (· ≥ ·) ∧ (∀ x ∈ l, 1 ≤ x ∧ x ≤ k) ∧ l.sum = n := by
  induction n using Nat.strongRecOn generalizing k l with
  | _ n ih =>
    cases n with
    | zero =>
      rw [partsLE]
      constructor
      · intro h; simp at h; subst h; simp
      · rintro ⟨-, h1, h2⟩
        cases l with
        | nil => simp
        | cons a t => have := h1 a (by simp); simp at h2; omega
    | succ n =>
      rw [partsLE]
      simp only [List.mem_flatMap, List.mem_range, List.mem_map]
      constructor
      · rintro ⟨i, hi, l', hl', rfl⟩
        rw [ih (n - i) (by omega)] at hl'
        obtain ⟨h1, h2, h3⟩ := hl'
        refine ⟨List.pairwise_cons.2 ⟨fun x hx => (h2 x hx).2, h1⟩, ?_, ?_⟩
        · intro x hx
          simp only [List.mem_cons] at hx
          rcases hx with rfl | hx
          · omega
          · have := h2 x hx; omega
        · simp; omega
      · rintro ⟨h1, h2, h3⟩
        cases l with
        | nil => simp at h3
        | cons a t =>
          have ha := h2 a (by simp)
          simp only [List.sum_cons] at h3
          refine ⟨a - 1, by omega, t, ?_, by congr 1; omega⟩
          rw [ih (n - (a - 1)) (by omega)]
          refine ⟨(List.pairwise_cons.1 h1).2, ?_, by omega⟩
          intro x hx
          have := (List.pairwise_cons.1 h1).1 x hx
          have := h2 x (by simp [hx])
          omega

theorem nodup_partsLE (n k : Nat) : (partsLE n k).Nodup := by
  induction n using Nat.strongRecOn generalizing k with
  | _ n ih =>
    cases n with
    | zero => rw [partsLE]; simp
    | succ n =>
      rw [partsLE]
      unfold List.Nodup
      rw [List.pairwise_flatMap]
      refine ⟨fun i _ => ?_, ?_⟩
      · rw [List.pairwise_map]
        exact (ih (n - i) (by omega) (i + 1)).imp (fun h1 h2 => h1 (List.cons.inj h2).2)
      · refine List.nodup_range.imp ?_
        intro a b hab x hx y hy hxy
        simp only [List.mem_map] at hx hy
        obtain ⟨_, _, rfl⟩ := hx
        obtain ⟨_, _, rfl⟩ := hy
        exact hab (by have := (List.cons.inj hxy).1; omega)

theorem le_sum_of_mem {l : List Nat} {x : Nat} (h : x ∈ l) : x ≤ l.sum := by
  induction l with
  | nil => simp at h
  | cons a t ih =>
    simp only [List.mem_cons] at h
    simp only [List.sum_cons]
    rcases h with rfl | h
    · omega
    · have := ih h; omega

theorem mem_allPartitions (n : Nat) (l : List Nat) : l ∈ allPartitions n ↔ IsPartition n l := by
  unfold allPartitions IsPartition
  rw [mem_partsLE]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, fun x hx => (h2 x hx).1, h3⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, fun x hx => ⟨h2 x hx, ?_⟩, h3⟩
    subst h3
    exact le_sum_of_mem hx

theorem nodup_allPartitions (n : Nat) : (allPartitions n).Nodup := nodup_partsLE n n

theorem mem_Q_eu_od_list {n : Nat} {l : List Nat} :
    l ∈ Q_eu_od_list n ↔ IsQ_eu_od n l := by
  unfold Q_eu_od_list
  rw [List.mem_filter, mem_allPartitions]
  constructor
  · rintro ⟨-, h⟩; exact of_decide_eq_true h
  · intro h; exact ⟨h.1, decide_eq_true h⟩

theorem nodup_Q_eu_od_list (n : Nat) : (Q_eu_od_list n).Nodup :=
  (nodup_allPartitions n).filter _

theorem mem_Q_od_eu_A_list {n : Nat} {l : List Nat} :
    l ∈ Q_od_eu_A_list n ↔ IsQ_od_eu_A n l := by
  unfold Q_od_eu_A_list
  rw [List.mem_filter, mem_allPartitions]
  constructor
  · rintro ⟨-, h⟩; exact of_decide_eq_true h
  · intro h; exact ⟨h.1, decide_eq_true h⟩

theorem nodup_Q_od_eu_A_list (n : Nat) : (Q_od_eu_A_list n).Nodup :=
  (nodup_allPartitions n).filter _

theorem nodup_map_of_injOn {α β : Type} {f : α → β} {l : List α} (hl : l.Nodup)
    (hf : ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hl
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hl.2 (fun x hx y hy h => hf x (by simp [hx]) y (by simp [hy]) h)⟩
    intro hmem
    rw [List.mem_map] at hmem
    obtain ⟨b, hb, hfb⟩ := hmem
    have := hf b (by simp [hb]) a (by simp) hfb
    subst this; exact hl.1 hb

theorem length_eq_of_mem_iff {α : Type} {l₁ l₂ : List α} (h₁ : l₁.Nodup) (h₂ : l₂.Nodup)
    (h : ∀ a, a ∈ l₁ ↔ a ∈ l₂) : l₁.length = l₂.length :=
  ((List.perm_ext_iff_of_nodup h₁ h₂).2 h).length_eq

theorem length_le_of_nodup_subset {α : Type} [BEq α] [LawfulBEq α] {l₁ l₂ : List α} (h₁ : l₁.Nodup)
    (hsub : ∀ a ∈ l₁, a ∈ l₂) : l₁.length ≤ l₂.length := by
  induction l₁ generalizing l₂ with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at h₁
    have ha : a ∈ l₂ := hsub a (by simp)
    have hperm := List.perm_cons_erase ha
    have hlen : l₂.length = (l₂.erase a).length + 1 := by
      have := hperm.length_eq; simp at this; exact this
    rw [List.length_cons, hlen]
    have ht : t.length ≤ (l₂.erase a).length := ih h₁.2 (fun x hx => by
      have hne : x ≠ a := fun heq => h₁.1 (heq ▸ hx)
      exact (List.mem_erase_of_ne hne).2 (hsub x (by simp [hx])))
    omega

theorem mem_P_ge2_inc {m : Nat} {l : List Nat} :
    l ∈ P_ge2_inc m ↔ l.Pairwise (· ≤ ·) ∧ (∀ x ∈ l, x ≥ 2) ∧ l.sum = m := by
  unfold P_ge2_inc
  rw [List.mem_map]
  constructor
  · rintro ⟨l', hl', rfl⟩
    rw [List.mem_filter, mem_allPartitions] at hl'
    obtain ⟨⟨hdec, _, hsum⟩, hge2⟩ := hl'
    have hge2' := of_decide_eq_true hge2
    refine ⟨?_, fun x hx => hge2' x (List.mem_reverse.1 hx), by rw [List.sum_reverse, hsum]⟩
    rw [List.pairwise_reverse]
    exact hdec.imp (fun h => h)
  · rintro ⟨hinc, hge2, hsum⟩
    refine ⟨l.reverse, ?_, List.reverse_reverse l⟩
    rw [List.mem_filter, mem_allPartitions]
    refine ⟨⟨?_, fun x hx => by have := hge2 x (List.mem_reverse.1 hx); omega,
      by rw [List.sum_reverse, hsum]⟩,
      decide_eq_true (fun x hx => hge2 x (List.mem_reverse.1 hx))⟩
    rw [List.pairwise_reverse]
    exact hinc.imp (fun h => h)

theorem nodup_P_ge2_inc (m : Nat) : (P_ge2_inc m).Nodup :=
  nodup_map_of_injOn ((nodup_allPartitions m).filter _)
    (fun _ _ _ _ h => List.reverse_inj.1 h)
