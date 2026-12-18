/-
Kaan Basmacı, Complete Resolution of the Remaining Section 10 Conjectures
on Parity Bias in Integer Partitions, lean_10_3a.
https://zenodo.org/records/24783514
Adapted for Lean 4.35.0 and the Lean4Human verifier. Header and comments
updated. The archive licenses the paper and documentation under CC BY 4.0
and the Lean verification code under the MIT License.
Simplified proof steps and updated Lean lemmas where needed.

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

import Conjecture10_3a.Bounds

/-!
# Lemmas A4 and A5 for Conjecture 10.3, Part (a)

- **Lemma A4** (`total_deficit_le`):
  For `m ≥ 2`, `((P_ge2_inc m).map deficit).sum ≤ 5 * m * m + 60 * m + 15`.
- **Lemma A5** (`total_surplus_ge`, `p_gt_4_q_od_ge_260`):
  For all `m ≥ 260`, `((P_ge2_inc m).map surplus).sum ≥ 5 * m * m + 60 * m + 15`,
  hence `(allPartitions m).length > 4 * (Q_od_eu_A_list (2 * m)).length`.
-/

namespace C10_3a

/-! ## Helper: 3-block decomposition for `distinctCount l = 3` -/

theorem eq_three_blocks_of_distinctCount_three (l : List Nat) (hinc : l.Pairwise (· ≤ ·))
    (h3 : distinctCount l = 3) :
    ∃ x y z a b c, x < y ∧ y < z ∧ a ≥ 1 ∧ b ≥ 1 ∧ c ≥ 1 ∧
      l = List.replicate a x ++ List.replicate b y ++ List.replicate c z := by
  induction l with
  | nil => simp [distinctCount, dedupSorted] at h3
  | cons u t ih =>
    cases t with
    | nil => simp [distinctCount, dedupSorted] at h3
    | cons v t' =>
      rw [List.pairwise_cons] at hinc
      unfold distinctCount dedupSorted at h3
      split at h3
      · rename_i heq; subst heq
        obtain ⟨x, y, z, a, b, c, hxy, hyz, ha, hb, hc, ht⟩ := ih hinc.2 h3
        have hux : u = x := by
          cases a with | zero => omega | succ a' => simp [List.replicate_succ] at ht; exact ht.1
        subst hux
        exact ⟨u, y, z, a + 1, b, c, hxy, hyz, by omega, hb, hc, by
          rw [List.replicate_succ, List.cons_append, List.cons_append, ← ht]⟩
      · rename_i hne
        simp only [List.length_cons] at h3
        have hd2 : distinctCount (v :: t') = 2 := by unfold distinctCount; omega
        obtain ⟨y, z, b, c, hyz, hb, hc, ht⟩ := eq_two_blocks_of_distinctCount_two (v :: t') hinc.2 hd2
        have hvy : v = y := by
          cases b with | zero => omega | succ b' => simp [List.replicate_succ] at ht; exact ht.1
        subst hvy
        have huv : u < v := by have := hinc.1 v (by simp); omega
        exact ⟨u, v, z, 1, b, c, huv, hyz, by omega, hb, hc, by
          rw [List.append_assoc, ← ht]; rfl⟩

theorem sum_replicate (c x : Nat) : (List.replicate c x).sum = c * x := by
  induction c with
  | zero => simp
  | succ k ih => simp [List.replicate_succ, Nat.add_mul]; omega

theorem headD_replicate_append (a x : Nat) (ha : a ≥ 1) (rest : List Nat) :
    (List.replicate a x ++ rest).headD 0 = x := by
  cases a with | zero => omega | succ a' => rfl

theorem getElem?_blocks3_le_a (a b c x y z i : Nat) (hi : i < a) :
    (List.replicate a x ++ List.replicate b y ++ List.replicate c z)[i]?.getD 0 = x := by
  rw [List.append_assoc, List.getElem?_append_left (by simp; omega)]
  have hlt : i < (List.replicate a x).length := by simp; omega
  rw [List.getElem?_eq_getElem hlt, List.getElem_replicate, Option.getD_some]

theorem getElem?_blocks3_mid (a b c x y z i : Nat) (h1 : a ≤ i) (h2 : i < a + b) :
    (List.replicate a x ++ List.replicate b y ++ List.replicate c z)[i]?.getD 0 = y := by
  rw [List.append_assoc, List.getElem?_append_right (by simp; omega)]
  simp only [List.length_replicate]
  rw [List.getElem?_append_left (by simp; omega)]
  have hlt : i - a < (List.replicate b y).length := by simp; omega
  rw [List.getElem?_eq_getElem hlt, List.getElem_replicate, Option.getD_some]

theorem getElem?_blocks3_hi (a b c x y z i : Nat) (h1 : a + b ≤ i) (h2 : i < a + b + c) :
    (List.replicate a x ++ List.replicate b y ++ List.replicate c z)[i]?.getD 0 = z := by
  rw [List.getElem?_append_right (by simp; omega)]
  simp only [List.length_append, List.length_replicate]
  have hlt : i - (a + b) < (List.replicate c z).length := by simp; omega
  rw [List.getElem?_eq_getElem hlt, List.getElem_replicate, Option.getD_some]

theorem getElem?_blocks2_lo (a b x y i : Nat) (hi : i < a) :
    (List.replicate a x ++ List.replicate b y)[i]?.getD 0 = x := by
  rw [List.getElem?_append_left (by simp; omega)]
  have hlt : i < (List.replicate a x).length := by simp; omega
  rw [List.getElem?_eq_getElem hlt, List.getElem_replicate, Option.getD_some]

theorem getElem?_blocks2_hi (a b x y i : Nat) (h1 : a ≤ i) (h2 : i < a + b) :
    (List.replicate a x ++ List.replicate b y)[i]?.getD 0 = y := by
  rw [List.getElem?_append_right (by simp; omega)]
  simp only [List.length_replicate]
  have hlt : i - a < (List.replicate b y).length := by simp; omega
  rw [List.getElem?_eq_getElem hlt, List.getElem_replicate, Option.getD_some]

/-! ## Helper: Bound sum of `f` over a list by partitioning into buckets -/

theorem sum_map_le_of_bound {α : Type} (l : List α) (f : α → Nat) (c : Nat)
    (hc : ∀ a ∈ l, f a ≤ c) : (l.map f).sum ≤ c * l.length := by
  have h := sum_map_le l f (fun _ => c) hc
  rwa [sum_map_const] at h

/-- Split a list into `p` and `¬p` and bound the sum. -/
theorem sum_map_split {α : Type} (l : List α) (p : α → Bool) (f : α → Nat) (A B C : Nat)
    (hC : A + B ≤ C)
    (h1 : ((l.filter p).map f).sum ≤ A)
    (h2 : ((l.filter (fun a => !p a)).map f).sum ≤ B) :
    (l.map f).sum ≤ C := by
  have h := sum_map_filter_add l p f; omega

/-! ## Counting helpers for fixed `z₁` and `distinctCount` -/

/-- At most 1 list in `P_ge2_inc m` has `headD 0 = z` and `distinctCount = 1`. -/
theorem count_fixed_head_d1 (m z : Nat) (hz : z ≥ 1) :
    ((P_ge2_inc m).filter (fun π => decide (π.headD 0 = z ∧ distinctCount π = 1))).length ≤ 1 := by
  let L := (P_ge2_inc m).filter (fun π => decide (π.headD 0 = z ∧ distinctCount π = 1))
  have hnd : L.Nodup := (nodup_P_ge2_inc m).filter _
  have hall_eq : ∀ l₁ ∈ L, ∀ l₂ ∈ L, l₁ = l₂ := by
    intro l₁ h₁ l₂ h₂
    simp only [L, List.mem_filter, mem_P_ge2_inc, decide_eq_true_eq] at h₁ h₂
    obtain ⟨x₁, c₁, hc₁, rfl⟩ := eq_replicate_of_distinctCount_one l₁ h₁.1.1 h₁.2.2
    obtain ⟨x₂, c₂, hc₂, rfl⟩ := eq_replicate_of_distinctCount_one l₂ h₂.1.1 h₂.2.2
    have hx1 : x₁ = z := by
      have := h₁.2.1; cases c₁ with | zero => omega | succ _ => simpa [List.replicate_succ] using this
    have hx2 : x₂ = z := by
      have := h₂.2.1; cases c₂ with | zero => omega | succ _ => simpa [List.replicate_succ] using this
    subst x₁; subst x₂
    have hs1 : c₁ * z = m := by rw [← sum_replicate]; exact h₁.1.2.2
    have hs2 : c₂ * z = m := by rw [← sum_replicate]; exact h₂.1.2.2
    have hc : c₁ = c₂ := Nat.eq_of_mul_eq_mul_right (by omega) (hs1.trans hs2.symm)
    rw [hc]
  change L.length ≤ 1
  cases hL : L with
  | nil => simp
  | cons a t =>
    cases t with
    | nil => simp
    | cons b t' =>
      rw [hL, List.nodup_cons] at hnd
      have hab : a = b := hall_eq a (by simp [hL]) b (by simp [hL])
      subst hab; exact absurd (by simp) hnd.1

/-- Count of `π ∈ P_ge2_inc m` with `headD 0 = z`, `distinctCount π = 2`, and multiplicity of `z`
at most `A` is `≤ A * m`. -/
theorem count_fixed_head_d2_bdd (m z A : Nat) (hz : z ≥ 1) (L : List (List Nat)) (hnd : L.Nodup)
    (hL : ∀ π ∈ L, π ∈ P_ge2_inc m ∧ π.headD 0 = z ∧ distinctCount π = 2 ∧
      (π.filter (fun u => u == z)).length ≤ A) :
    L.length ≤ A * m := by
  let key : List Nat → Nat × Nat := fun π => ((π.filter (fun u => u == z)).length, π.reverse.headD 0)
  let target := (List.range A).flatMap (fun a =>
    (divList (m - (a + 1) * z)).map (fun y => (a + 1, y)))
  have htarget_len : target.length ≤ A * m := by
    simp only [target, length_flatMap, List.length_map]
    have h1 := sum_map_le (List.range A) (fun a => (divList (m - (a + 1) * z)).length) (fun _ => m)
      (fun a _ => by have := divCount_le_self (m - (a + 1) * z); unfold divCount at this; omega)
    rw [sum_map_const, List.length_range, Nat.mul_comm] at h1
    exact h1
  have hkey_blocks : ∀ y a b, z < y → a ≥ 1 → b ≥ 1 →
      key (List.replicate a z ++ List.replicate b y) = (a, y) := by
    intro y a b hzy ha hb
    have hfilt : (List.replicate a z ++ List.replicate b y).filter (fun u => u == z) = List.replicate a z := by
      rw [List.filter_append]
      have h1 : (List.replicate a z).filter (fun u => u == z) = List.replicate a z := by
        rw [List.filter_eq_self]; intro u hu; rw [List.mem_replicate] at hu; simp [hu.2]
      have h2 : (List.replicate b y).filter (fun u => u == z) = [] := by
        rw [List.filter_eq_nil_iff]; intro u hu; rw [List.mem_replicate] at hu; simp; omega
      rw [h1, h2, List.append_nil]
    have hlast : (List.replicate a z ++ List.replicate b y).reverse.headD 0 = y := by
      rw [List.reverse_append, List.reverse_replicate]
      cases b with | zero => omega | succ _ => rfl
    simp only [key, hfilt, List.length_replicate, hlast]
  have hinj : ∀ π₁ ∈ L, ∀ π₂ ∈ L, key π₁ = key π₂ → π₁ = π₂ := by
    intro π₁ h₁ π₂ h₂ heq
    have hp1 := hL π₁ h₁; have hp2 := hL π₂ h₂
    obtain ⟨x₁, y₁, a₁, b₁, hxy₁, ha₁, hb₁, rfl⟩ :=
      eq_two_blocks_of_distinctCount_two π₁ (mem_P_ge2_inc.1 hp1.1).1 hp1.2.2.1
    obtain ⟨x₂, y₂, a₂, b₂, hxy₂, ha₂, hb₂, rfl⟩ :=
      eq_two_blocks_of_distinctCount_two π₂ (mem_P_ge2_inc.1 hp2.1).1 hp2.2.2.1
    have hx1 : x₁ = z := by rw [headD_replicate_append a₁ x₁ ha₁] at hp1; exact hp1.2.1
    have hx2 : x₂ = z := by rw [headD_replicate_append a₂ x₂ ha₂] at hp2; exact hp2.2.1
    subst x₁; subst x₂
    rw [hkey_blocks y₁ a₁ b₁ hxy₁ ha₁ hb₁, hkey_blocks y₂ a₂ b₂ hxy₂ ha₂ hb₂] at heq
    have ha : a₁ = a₂ := congrArg Prod.fst heq
    have hy : y₁ = y₂ := congrArg Prod.snd heq
    subst ha hy
    have hs1 := (mem_P_ge2_inc.1 hp1.1).2.2
    have hs2 := (mem_P_ge2_inc.1 hp2.1).2.2
    rw [List.sum_append, sum_replicate, sum_replicate] at hs1 hs2
    have hb : b₁ = b₂ := Nat.eq_of_mul_eq_mul_right (by omega : 0 < y₁) (by omega : b₁ * y₁ = b₂ * y₁)
    rw [hb]
  have hsub : ∀ p ∈ L.map key, p ∈ target := by
    intro p hp
    rw [List.mem_map] at hp
    obtain ⟨π, hπ, rfl⟩ := hp
    have hinfo := hL π hπ
    obtain ⟨x, y, a, b, hxy, ha, hb, rfl⟩ :=
      eq_two_blocks_of_distinctCount_two π (mem_P_ge2_inc.1 hinfo.1).1 hinfo.2.2.1
    have hx : x = z := by rw [headD_replicate_append a x ha] at hinfo; exact hinfo.2.1
    subst x
    rw [hkey_blocks y a b hxy ha hb]
    have ha_le : a ≤ A := by
      have h1 := hinfo.2.2.2
      have hfilt : (List.replicate a z ++ List.replicate b y).filter (fun u => u == z) = List.replicate a z := by
        rw [List.filter_append]
        have hf1 : (List.replicate a z).filter (fun u => u == z) = List.replicate a z := by
          rw [List.filter_eq_self]; intro u hu; rw [List.mem_replicate] at hu; simp [hu.2]
        have hf2 : (List.replicate b y).filter (fun u => u == z) = [] := by
          rw [List.filter_eq_nil_iff]; intro u hu; rw [List.mem_replicate] at hu; simp; omega
        rw [hf1, hf2, List.append_nil]
      rw [hfilt, List.length_replicate] at h1; exact h1
    have hsum := (mem_P_ge2_inc.1 hinfo.1).2.2
    rw [List.sum_append, sum_replicate, sum_replicate] at hsum
    simp only [target, List.mem_flatMap, List.mem_map, List.mem_range, mem_divList]
    refine ⟨a - 1, by omega, y, ⟨by omega, ?_, ?_⟩, by congr 1; omega⟩
    · have : 1 * y ≤ b * y := Nat.mul_le_mul_right y hb
      have : a - 1 + 1 = a := by omega
      rw [this]; omega
    · have : a - 1 + 1 = a := by omega
      rw [this, show m - a * z = b * y by omega, Nat.mul_mod_left]
  have hle := length_le_of_nodup_subset (nodup_map_of_injOn hnd hinj) hsub
  simp only [List.length_map] at hle
  exact Nat.le_trans hle htarget_len

/-! ## Lemma A4: Deficit bounds for `z₁ = 2`, `z₁ = 3`, `z₁ = 4` -/

theorem deficit_z2_le (m : Nat) :
    (((P_ge2_inc m).filter (fun π => decide (π.headD 0 = 2 ∧ deficit π > 0))).map deficit).sum ≤
    3 * m * m + 2 * m + 5 := by
  let L2 := (P_ge2_inc m).filter (fun π => decide (π.headD 0 = 2 ∧ deficit π > 0))
  have hL2_nd : L2.Nodup := (nodup_P_ge2_inc m).filter _
  -- Every π ∈ L2 has vCount π = 1, distinctCount π ≤ 3, and 1 ∈ Vlist π
  have hL2_props : ∀ π ∈ L2, π ∈ P_ge2_inc m ∧ π.headD 0 = 2 ∧ vCount π = 1 ∧
      distinctCount π ≤ 3 ∧ 1 ∈ Vlist π := by
    intro π hπ
    simp only [L2, List.mem_filter, decide_eq_true_eq] at hπ
    have hv_le : vCount π ≤ 1 := by have := vCount_le_head_sub_one π; omega
    have hdef : 4 * vCount π > (π.headD 0 - 1) * distinctCount π := by
      unfold deficit fibreVal at hπ; omega
    rw [hπ.2.1] at hdef
    have hv1 : vCount π = 1 := by omega
    have hd3 : distinctCount π ≤ 3 := by omega
    have h1mem : 1 ∈ Vlist π := by
      cases hV : Vlist π with
      | nil => unfold vCount at hv1; rw [hV] at hv1; simp at hv1
      | cons k ks =>
        have hk : k ∈ Vlist π := by simp [hV]
        rw [mem_Vlist, ← headD_eq_getElem0] at hk
        have : k = 1 := by omega
        subst this; simp
    exact ⟨hπ.1, hπ.2.1, hv1, hd3, h1mem⟩
  -- Split L2 by distinctCount π: = 1, = 2, = 3
  apply sum_map_split L2 (fun π => decide (distinctCount π = 1)) deficit 3 (3 * m * m + 2 * m + 2) _ (by omega)
  · -- distinctCount = 1: at most 1 list, deficit ≤ 3
    have hsub : (L2.filter (fun π => decide (distinctCount π = 1))).length ≤ 1 := by
      have h1 := count_fixed_head_d1 m 2 (by omega)
      have hle := length_le_of_nodup_subset
        (l₁ := L2.filter (fun π => decide (distinctCount π = 1)))
        (l₂ := (P_ge2_inc m).filter (fun π => decide (π.headD 0 = 2 ∧ distinctCount π = 1)))
        (hL2_nd.filter _) (fun π hπ => by
        simp only [L2, List.mem_filter, decide_eq_true_eq] at hπ ⊢
        exact ⟨hπ.1.1, hπ.1.2.1, hπ.2⟩)
      omega
    have hbd := sum_map_le_of_bound (L2.filter (fun π => decide (distinctCount π = 1))) deficit 3
      (fun π hπ => by
        have hp := hL2_props π (List.mem_filter.1 hπ).1
        have hd1 : distinctCount π = 1 := of_decide_eq_true (List.mem_filter.1 hπ).2
        unfold deficit fibreVal; rw [hp.2.1, hd1]; omega)
    omega
  · -- distinctCount ∈ {2, 3}
    let L23 := L2.filter (fun π => !decide (distinctCount π = 1))
    apply sum_map_split L23 (fun π => decide (distinctCount π = 2)) deficit (2 * m + 2) (3 * m * m) _ (by omega)
    · -- distinctCount = 2: deficit = 4 - 2 = 2. Multiplicity of 2 is ≤ 2 (since 1 ∈ Vlist π)!
      -- Wait: if mult(2) = 1 and distinctCount = 2, then 1 ∈ Vlist π forces ℓ = 2 (π = [2, m - 2])!
      -- If mult(2) = 2 and distinctCount = 2, then count_fixed_head_d2_bdd with A = 2 gives ≤ 2*m...
      -- Even simpler: mult(2) ≤ 2 ALWAYS when 1 ∈ Vlist π!
      -- Actually count_fixed_head_d2_bdd with A = 2 gives ≤ 2*m lists, times deficit 2 = 4*m...
      -- Let's check: with A = 1 for mult(2)=1 (actually ≤ 1 list!) and A = 2 for mult(2)=2 (≤ m lists!),
      -- total is ≤ m + 1 lists, times deficit 2 = 2*m + 2!
      let L2_d2 := L23.filter (fun π => decide (distinctCount π = 2))
      have hlen_d2 : L2_d2.length ≤ m + 1 := by
        apply Nat.le_trans (by
          have : ∀ (l : List (List Nat)) (p : List Nat → Bool),
              l.length = (l.filter p).length + (l.filter (fun x => !p x)).length := by
            intro l p; induction l with
            | nil => simp
            | cons a t ih => simp only [List.length_cons, List.filter_cons]; cases p a <;> simp <;> omega
          exact Nat.le_of_eq (this L2_d2 (fun π => decide (π.length = 2))))
        -- Case 1: π.length = 2 → π = [2, m - 2] (at most 1 list!)
        have h1 : (L2_d2.filter (fun π => decide (π.length = 2))).length ≤ 1 := by
          let S := L2_d2.filter (fun π => decide (π.length = 2))
          have hnd : S.Nodup := ((hL2_nd.filter _).filter _).filter _
          have hall : ∀ l₁ ∈ S, ∀ l₂ ∈ S, l₁ = l₂ := by
            intro l₁ h₁ l₂ h₂
            simp only [S, L2_d2, L23, List.mem_filter, decide_eq_true_eq] at h₁ h₂
            have hp1 := hL2_props l₁ h₁.1.1.1; have hp2 := hL2_props l₂ h₂.1.1.1
            have hm1 := mem_P_ge2_inc.1 hp1.1; have hm2 := mem_P_ge2_inc.1 hp2.1
            cases l₁ with | nil => simp at h₁ | cons a₁ t₁ =>
            cases t₁ with | nil => simp at h₁ | cons b₁ u₁ =>
            cases u₁ with | cons _ _ => simp at h₁ | nil =>
            cases l₂ with | nil => simp at h₂ | cons a₂ t₂ =>
            cases t₂ with | nil => simp at h₂ | cons b₂ u₂ =>
            cases u₂ with | cons _ _ => simp at h₂ | nil =>
            have ha1 : a₁ = 2 := hp1.2.1
            have ha2 : a₂ = 2 := hp2.2.1
            simp at hm1 hm2; subst ha1 ha2; congr 1; congr 1; omega
          change S.length ≤ 1
          cases hS : S with
          | nil => simp
          | cons a t => cases t with
            | nil => simp
            | cons b t' =>
              rw [hS, List.nodup_cons] at hnd
              have := hall a (by simp [hS]) b (by simp [hS]); subst this; exact absurd (by simp) hnd.1
        -- Case 2: π.length ≥ 3 and distinctCount π = 2 and 1 ∈ Vlist π → π = 2 :: 2 :: replicate b y
        -- (mult(2) = 2), so π.drop 2 has distinctCount = 1 and sum m - 4 → ≤ divCount (m - 4) ≤ m!
        have h2 : (L2_d2.filter (fun π => !decide (π.length = 2))).length ≤ m := by
          let S := L2_d2.filter (fun π => !decide (π.length = 2))
          have hnd : S.Nodup := ((hL2_nd.filter _).filter _).filter _
          have hdrop_eq : ∀ π ∈ S, π = [2, 2] ++ π.drop 2 ∧
              (π.drop 2).Pairwise (· ≤ ·) ∧ (∀ u ∈ π.drop 2, u ≥ 1) ∧
              (π.drop 2).sum = m - 4 ∧ distinctCount (π.drop 2) = 1 := by
            intro π hπ
            simp only [S, L2_d2, L23, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not,
              decide_eq_true_eq] at hπ
            have hp := hL2_props π hπ.1.1.1
            have hm := mem_P_ge2_inc.1 hp.1
            obtain ⟨x, y, a, b, hxy, ha, hb, rfl⟩ := eq_two_blocks_of_distinctCount_two π hm.1 hπ.1.2
            have hx : x = 2 := by rw [headD_replicate_append a x ha] at hp; exact hp.2.1
            subst hx
            have h1v := mem_Vlist.1 hp.2.2.2.2
            have hlen_ne2 : a + b ≠ 2 := by simp at hπ; omega
            have hgap : (List.replicate a 2 ++ List.replicate b y)[2]?.getD 0 ≥
                (List.replicate a 2 ++ List.replicate b y)[1]?.getD 0 + 1 := by
              rcases h1v.2.2.2 with hEq | h
              · simp at hEq; omega
              · exact h
            -- If a ≥ 3 then [2] = 2 and [1] = 2, contradiction. If a = 1 then b ≥ 2 so [1] = y and [2] = y, contradiction!
            have ha2 : a = 2 := by
              by_cases ha3 : a ≥ 3
              · rw [getElem?_blocks2_lo a b 2 y 2 (by omega), getElem?_blocks2_lo a b 2 y 1 (by omega)] at hgap; omega
              · by_cases ha1 : a = 1
                · subst ha1
                  rw [getElem?_blocks2_hi 1 b 2 y 2 (by omega) (by omega),
                      getElem?_blocks2_hi 1 b 2 y 1 (by omega) (by omega)] at hgap; omega
                · omega
            subst ha2
            have hdrop : (List.replicate 2 2 ++ List.replicate b y).drop 2 = List.replicate b y := by
              simp
            rw [hdrop]
            refine ⟨rfl, ?_, ?_, ?_, ?_⟩
            · clear hπ hp hm h1v hlen_ne2 hgap hdrop hb
              induction b with
              | zero => simp
              | succ k ih => rw [List.replicate_succ, List.pairwise_cons]; exact ⟨fun u hu => by rw [List.mem_replicate] at hu; omega, ih⟩
            · intro u hu; rw [List.mem_replicate] at hu; omega
            · have hsum := hm.2.2; rw [List.sum_append, sum_replicate] at hsum; omega
            · clear hπ hp hm h1v hlen_ne2 hgap hdrop
              induction b with
              | zero => omega
              | succ k ih =>
                cases k with
                | zero => rfl
                | succ k' =>
                  rw [List.replicate_succ, List.replicate_succ]
                  unfold distinctCount dedupSorted
                  simp only [ite_true]
                  exact ih (by omega)
          have hmap_nd : (S.map (List.drop 2)).Nodup := nodup_map_of_injOn hnd (fun a ha b hb heq => by
            rw [(hdrop_eq a ha).1, (hdrop_eq b hb).1, heq])
          have hle := count_d1_le_divCount (m - 4) (S.map (List.drop 2)) hmap_nd (fun l hl => by
            rw [List.mem_map] at hl; obtain ⟨π, hπ, rfl⟩ := hl; exact (hdrop_eq π hπ).2)
          simp only [List.length_map] at hle
          exact Nat.le_trans hle (Nat.le_trans (divCount_le_self (m - 4)) (by omega))
        omega
      have hbd := sum_map_le_of_bound L2_d2 deficit 2 (fun π hπ => by
        simp only [L2_d2, L23, List.mem_filter, decide_eq_true_eq] at hπ
        have hp := hL2_props π hπ.1.1
        unfold deficit fibreVal; rw [hp.2.1, hπ.2]; omega)
      change (L2_d2.map deficit).sum ≤ 2 * m + 2
      omega
    · -- distinctCount = 3: deficit = 4 - 3 = 1!
      let L2_d3 := L23.filter (fun π => !decide (distinctCount π = 2))
      have hL2_d3_nd : L2_d3.Nodup := (hL2_nd.filter _).filter _
      have hbd := sum_map_le_of_bound L2_d3 deficit 1 (fun π hπ => by
        simp only [L2_d3, L23, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not] at hπ
        have hp := hL2_props π hπ.1.1
        have hd3 : distinctCount π = 3 := by
          cases h : distinctCount π with
          | zero =>
            have h1v := mem_Vlist.1 hp.2.2.2.2
            cases hπ0 : π with
            | nil => simp [hπ0] at h1v
            | cons u t =>
              have hne : dedupSorted (u :: t) ≠ [] := by
                intro hn; have := mem_dedupSorted.2 (show u ∈ u :: t by simp); rw [hn] at this; simp at this
              unfold distinctCount at h; rw [hπ0] at h; cases h2 : dedupSorted (u :: t) with
              | nil => exact absurd h2 hne
              | cons _ _ => rw [h2] at h; simp at h
          | succ d' => omega
        unfold deficit fibreVal; rw [hp.2.1, hd3]; omega)
      -- Split L2_d3 by whether π[1] = 2 (a = 2, ≤ 2*m^2) or π[1] > 2 (a = 1, b = 1, ≤ m^2)
      have hlen_d3 : L2_d3.length ≤ 3 * m * m := by
        have hsplit_len : L2_d3.length =
            (L2_d3.filter (fun π => decide (π[1]?.getD 0 = 2))).length +
            (L2_d3.filter (fun π => !decide (π[1]?.getD 0 = 2))).length := by
          clear hbd
          induction L2_d3 with
          | nil => simp
          | cons a t ih => simp only [List.length_cons, List.filter_cons]; cases decide (a[1]?.getD 0 = 2) <;> simp <;> omega
        rw [hsplit_len]
        -- Subcase A: π[1] = 2 → a = 2, π = [2, 2] ++ τ with distinctCount τ = 2, sum m - 4 → ≤ 2*m^2
        have hA : (L2_d3.filter (fun π => decide (π[1]?.getD 0 = 2))).length ≤ 2 * m * m := by
          let S := L2_d3.filter (fun π => decide (π[1]?.getD 0 = 2))
          have hnd : S.Nodup := hL2_d3_nd.filter _
          have hdrop_eq : ∀ π ∈ S, π = [2, 2] ++ π.drop 2 ∧
              (π.drop 2).Pairwise (· ≤ ·) ∧ (∀ u ∈ π.drop 2, u ≥ 1) ∧
              (π.drop 2).sum = m - 4 ∧ distinctCount (π.drop 2) = 2 := by
            intro π hπ
            simp only [S, L2_d3, L23, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not,
              decide_eq_true_eq] at hπ
            have hp := hL2_props π hπ.1.1.1
            have hm := mem_P_ge2_inc.1 hp.1
            have hd3 : distinctCount π = 3 := by
              have hne : dedupSorted π ≠ [] := by
                have h1v := mem_Vlist.1 hp.2.2.2.2
                cases hπ0 : π with
                | nil => simp [hπ0] at h1v
                | cons u t => intro hn; have := mem_dedupSorted.2 (show u ∈ u :: t by simp); rw [hn] at this; simp at this
              have hpos : 0 < distinctCount π := by unfold distinctCount; cases h : dedupSorted π with | nil => exact absurd h hne | cons _ _ => simp
              omega
            obtain ⟨x, y, z, a, b, c, hxy, hyz, ha, hb, hc, rfl⟩ := eq_three_blocks_of_distinctCount_three π hm.1 hd3
            have hx : x = 2 := by rw [List.append_assoc, headD_replicate_append a x ha] at hp; exact hp.2.1
            subst hx
            have h1v := mem_Vlist.1 hp.2.2.2.2
            have ha2 : a = 2 := by
              by_cases ha1 : a = 1
              · subst ha1
                rw [getElem?_blocks3_mid 1 b c 2 y z 1 (by omega) (by omega)] at hπ; omega
              · by_cases ha3 : a ≥ 3
                · have hgap : (List.replicate a 2 ++ List.replicate b y ++ List.replicate c z)[2]?.getD 0 ≥
                      (List.replicate a 2 ++ List.replicate b y ++ List.replicate c z)[1]?.getD 0 + 1 := by
                    rcases h1v.2.2.2 with hEq | h
                    · simp at hEq; omega
                    · exact h
                  rw [getElem?_blocks3_le_a a b c 2 y z 2 (by omega),
                      getElem?_blocks3_le_a a b c 2 y z 1 (by omega)] at hgap; omega
                · omega
            subst ha2
            have hdrop : (List.replicate 2 2 ++ List.replicate b y ++ List.replicate c z).drop 2 =
                List.replicate b y ++ List.replicate c z := by
              rw [List.append_assoc, List.drop_left' (show (List.replicate 2 2).length = 2 by simp)]
            rw [hdrop]
            refine ⟨by rw [List.append_assoc]; rfl, ?_, ?_, ?_, ?_⟩
            · have h1 := hm.1; rw [List.append_assoc, List.pairwise_append] at h1; exact h1.2.1
            · intro u hu; have := hm.2.1 u (by rw [List.append_assoc]; exact List.mem_append.2 (Or.inr hu)); omega
            · have hsum := hm.2.2; rw [List.append_assoc, List.sum_append, sum_replicate] at hsum; omega
            · -- distinctCount (replicate b y ++ replicate c z) = 2 since y < z, b ≥ 1, c ≥ 1
              clear hπ hp hm h1v hdrop
              have hd_rep : ∀ k w, k ≥ 1 → dedupSorted (List.replicate k w) = [w] := by
                intro k w hk; induction k with
                | zero => omega
                | succ k' ih =>
                  cases k' with
                  | zero => rfl
                  | succ k'' =>
                    rw [List.replicate_succ, List.replicate_succ]
                    simp only [dedupSorted, ite_true]
                    rw [← List.replicate_succ]; exact ih (by omega)
              have hd_app : ∀ k, k ≥ 1 → dedupSorted (List.replicate k y ++ List.replicate c z) = [y, z] := by
                intro k hk; induction k with
                | zero => omega
                | succ k' ih =>
                  cases k' with
                  | zero =>
                    cases c with
                    | zero => omega
                    | succ c' =>
                      rw [List.replicate_succ, List.replicate_zero, List.cons_append, List.nil_append, List.replicate_succ]
                      simp only [dedupSorted, ite_eq_right (by omega : y ≠ z)]
                      congr 1; rw [← List.replicate_succ]; exact hd_rep (c' + 1) z (by omega)
                  | succ k'' =>
                    rw [List.replicate_succ, List.replicate_succ, List.cons_append, List.cons_append]
                    simp only [dedupSorted, ite_true]
                    rw [← List.cons_append, ← List.replicate_succ]
                    exact ih (by omega)
              unfold distinctCount; rw [hd_app b hb]; rfl
          have hmap_nd : (S.map (List.drop 2)).Nodup := nodup_map_of_injOn hnd (fun a ha b hb heq => by
            rw [(hdrop_eq a ha).1, (hdrop_eq b hb).1, heq])
          have hle := count_d2_le (m - 4) (S.map (List.drop 2)) hmap_nd (fun l hl => by
            rw [List.mem_map] at hl; obtain ⟨π, hπ, rfl⟩ := hl; exact (hdrop_eq π hπ).2)
          simp only [List.length_map] at hle
          have hsq : 2 * (m - 4) * (m - 4) ≤ 2 * m * m := by
            rw [Nat.mul_assoc 2 (m - 4), Nat.mul_assoc 2 m]
            exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul (by omega) (by omega))
          exact Nat.le_trans hle hsq
        -- Subcase B: π[1] ≠ 2 → a = 1, b = 1 (since 1 ∈ Vlist π!), π = [2, y] ++ replicate c z
        -- Map π ↦ (y, z) into (range m).flatMap (fun y => (divList (m - 2 - y)).map (fun z => (y, z)))
        have hB : (L2_d3.filter (fun π => !decide (π[1]?.getD 0 = 2))).length ≤ m * m := by
          let S := L2_d3.filter (fun π => !decide (π[1]?.getD 0 = 2))
          have hnd : S.Nodup := hL2_d3_nd.filter _
          let key : List Nat → Nat × Nat := fun π => (π[1]?.getD 0, π.reverse.headD 0)
          let target := (List.range m).flatMap (fun y => (divList (m - 2 - y)).map (fun z => (y, z)))
          have htarget_len : target.length ≤ m * m := by
            simp only [target, length_flatMap, List.length_map]
            have h1 := sum_map_le (List.range m) (fun y => (divList (m - 2 - y)).length) (fun _ => m)
              (fun y _ => by have := divCount_le_self (m - 2 - y); unfold divCount at this; omega)
            rw [sum_map_const, List.length_range] at h1; exact h1
          have hshape : ∀ π ∈ S, ∃ y z c, 2 < y ∧ y < z ∧ c ≥ 1 ∧
              π = 2 :: y :: List.replicate c z ∧ 2 + y + c * z = m := by
            intro π hπ
            simp only [S, L2_d3, L23, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not] at hπ
            have hp := hL2_props π hπ.1.1.1
            have hm := mem_P_ge2_inc.1 hp.1
            have hd3 : distinctCount π = 3 := by
              have hne : dedupSorted π ≠ [] := by
                have h1v := mem_Vlist.1 hp.2.2.2.2
                cases hπ0 : π with
                | nil => simp [hπ0] at h1v
                | cons u t => intro hn; have := mem_dedupSorted.2 (show u ∈ u :: t by simp); rw [hn] at this; simp at this
              have hpos : 0 < distinctCount π := by unfold distinctCount; cases h : dedupSorted π with | nil => exact absurd h hne | cons _ _ => simp
              omega
            obtain ⟨x, y, z, a, b, c, hxy, hyz, ha, hb, hc, rfl⟩ := eq_three_blocks_of_distinctCount_three π hm.1 hd3
            have hx : x = 2 := by rw [List.append_assoc, headD_replicate_append a x ha] at hp; exact hp.2.1
            subst hx
            have ha1 : a = 1 := by
              by_cases ha2 : a ≥ 2
              · rw [getElem?_blocks3_le_a a b c 2 y z 1 (by omega)] at hπ; exact absurd rfl hπ.2
              · omega
            subst ha1
            have h1v := mem_Vlist.1 hp.2.2.2.2
            have hb1 : b = 1 := by
              by_cases hb2 : b ≥ 2
              · have hgap : (List.replicate 1 2 ++ List.replicate b y ++ List.replicate c z)[2]?.getD 0 ≥
                    (List.replicate 1 2 ++ List.replicate b y ++ List.replicate c z)[1]?.getD 0 + 1 := by
                  rcases h1v.2.2.2 with hEq | h
                  · simp at hEq; omega
                  · exact h
                rw [getElem?_blocks3_mid 1 b c 2 y z 2 (by omega) (by omega),
                    getElem?_blocks3_mid 1 b c 2 y z 1 (by omega) (by omega)] at hgap; omega
              · omega
            subst hb1
            have hsum := hm.2.2
            rw [List.sum_append, List.sum_append, sum_replicate, sum_replicate, sum_replicate] at hsum
            exact ⟨y, z, c, hxy, hyz, hc, rfl, by omega⟩
          have hkey_eq : ∀ y z c, c ≥ 1 → key (2 :: y :: List.replicate c z) = (y, z) := by
            intro y z c hc
            have hlast : (2 :: y :: List.replicate c z).reverse.headD 0 = z := by
              have : 2 :: y :: List.replicate c z = [2, y] ++ List.replicate c z := rfl
              rw [this, List.reverse_append, List.reverse_replicate]
              cases c with | zero => omega | succ _ => rfl
            simp only [key, hlast]; rfl
          have hinj : ∀ π₁ ∈ S, ∀ π₂ ∈ S, key π₁ = key π₂ → π₁ = π₂ := by
            intro π₁ h₁ π₂ h₂ heq
            obtain ⟨y₁, z₁, c₁, hy₁, hz₁, hc₁, rfl, hs₁⟩ := hshape π₁ h₁
            obtain ⟨y₂, z₂, c₂, hy₂, hz₂, hc₂, rfl, hs₂⟩ := hshape π₂ h₂
            rw [hkey_eq y₁ z₁ c₁ hc₁, hkey_eq y₂ z₂ c₂ hc₂] at heq
            have hy : y₁ = y₂ := congrArg Prod.fst heq
            have hz : z₁ = z₂ := congrArg Prod.snd heq
            subst hy hz
            have hc : c₁ = c₂ := Nat.eq_of_mul_eq_mul_right (by omega : 0 < z₁) (by omega : c₁ * z₁ = c₂ * z₁)
            rw [hc]
          have hsub : ∀ p ∈ S.map key, p ∈ target := by
            intro p hp; rw [List.mem_map] at hp; obtain ⟨π, hπ, rfl⟩ := hp
            obtain ⟨y, z, c, hy, hz, hc, rfl, hs⟩ := hshape π hπ
            rw [hkey_eq y z c hc]
            simp only [target, List.mem_flatMap, List.mem_map, List.mem_range, mem_divList]
            have hcz : c * z ≥ z := by have := Nat.mul_le_mul_right z hc; omega
            refine ⟨y, by omega, z, ⟨by omega, by omega, ?_⟩, rfl⟩
            rw [show m - 2 - y = c * z by omega, Nat.mul_mod_left]
          have hle := length_le_of_nodup_subset (nodup_map_of_injOn hnd hinj) hsub
          simp only [List.length_map] at hle
          exact Nat.le_trans hle htarget_len
        have h3m : 2 * m * m + m * m = 3 * m * m := by
          rw [Nat.mul_assoc 2, Nat.mul_assoc 3, show (3 : Nat) = 2 + 1 by rfl, Nat.add_mul, Nat.one_mul]
        omega
      change (L2_d3.map deficit).sum ≤ 3 * m * m
      omega

theorem deficit_z3_le (m : Nat) :
    (((P_ge2_inc m).filter (fun π => decide (π.headD 0 = 3 ∧ deficit π > 0))).map deficit).sum ≤
    2 * m * m + 24 * m + 4 := by
  let L3 := (P_ge2_inc m).filter (fun π => decide (π.headD 0 = 3 ∧ deficit π > 0))
  have hL3_nd : L3.Nodup := (nodup_P_ge2_inc m).filter _
  have hL3_props : ∀ π ∈ L3, π ∈ P_ge2_inc m ∧ π.headD 0 = 3 ∧ vCount π ≤ 2 ∧
      1 ≤ vCount π ∧ distinctCount π ≤ 3 := by
    intro π hπ
    simp only [L3, List.mem_filter, decide_eq_true_eq] at hπ
    have hv_le : vCount π ≤ 2 := by have := vCount_le_head_sub_one π; omega
    have hdef : 4 * vCount π > (π.headD 0 - 1) * distinctCount π := by
      unfold deficit fibreVal at hπ; omega
    rw [hπ.2.1] at hdef
    exact ⟨hπ.1, hπ.2.1, hv_le, by omega, by omega⟩
  apply sum_map_split L3 (fun π => decide (distinctCount π = 1)) deficit 4 (2 * m * m + 24 * m) _ (by omega)
  · have hlen : (L3.filter (fun π => decide (distinctCount π = 1))).length ≤ 1 := by
      have h1 := count_fixed_head_d1 m 3 (by omega)
      have hle := length_le_of_nodup_subset
        (l₁ := L3.filter (fun π => decide (distinctCount π = 1)))
        (l₂ := (P_ge2_inc m).filter (fun π => decide (π.headD 0 = 3 ∧ distinctCount π = 1)))
        (hL3_nd.filter _) (fun π hπ => by
        simp only [L3, List.mem_filter, decide_eq_true_eq] at hπ ⊢
        exact ⟨hπ.1.1, hπ.1.2.1, hπ.2⟩)
      omega
    have hbd2 := sum_map_le_of_bound (L3.filter (fun π => decide (distinctCount π = 1))) deficit 4
      (fun π hπ => by
        have hp := hL3_props π (List.mem_filter.1 hπ).1
        have hv1 := vCount_le_distinctCount π (mem_P_ge2_inc.1 hp.1).1
        have hd1 : distinctCount π = 1 := of_decide_eq_true (List.mem_filter.1 hπ).2
        unfold deficit fibreVal; rw [hp.2.1, hd1]; omega)
    omega
  · let L3_23 := L3.filter (fun π => !decide (distinctCount π = 1))
    apply sum_map_split L3_23 (fun π => decide (distinctCount π = 2)) deficit (16 * m) (2 * m * m + 8 * m) _ (by omega)
    · -- distinctCount = 2: mult(3) ≤ 4 (since 1 ∈ Vlist or 2 ∈ Vlist), deficit ≤ 4 → ≤ 16*m
      let S := L3_23.filter (fun π => decide (distinctCount π = 2))
      have hlen : S.length ≤ 4 * m := by
        apply count_fixed_head_d2_bdd m 3 4 (by omega) S (((hL3_nd.filter _).filter _))
        intro π hπ
        simp only [S, L3_23, List.mem_filter, decide_eq_true_eq] at hπ
        have hp := hL3_props π hπ.1.1
        refine ⟨hp.1, hp.2.1, hπ.2, ?_⟩
        obtain ⟨x, y, a, b, hxy, ha, hb, rfl⟩ :=
          eq_two_blocks_of_distinctCount_two π (mem_P_ge2_inc.1 hp.1).1 hπ.2
        have hx : x = 3 := by rw [headD_replicate_append a x ha] at hp; exact hp.2.1
        subst hx
        have hfilt : (List.replicate a 3 ++ List.replicate b y).filter (fun u => u == 3) = List.replicate a 3 := by
          rw [List.filter_append]
          have hf1 : (List.replicate a 3).filter (fun u => u == 3) = List.replicate a 3 := by
            rw [List.filter_eq_self]; intro u hu; rw [List.mem_replicate] at hu; simp [hu.2]
          have hf2 : (List.replicate b y).filter (fun u => u == 3) = [] := by
            rw [List.filter_eq_nil_iff]; intro u hu; rw [List.mem_replicate] at hu; simp; omega
          rw [hf1, hf2, List.append_nil]
        rw [hfilt, List.length_replicate]
        by_cases ha5 : a ≥ 5
        · -- Then neither 1 nor 2 can be in Vlist, contradicting vCount ≥ 1!
          exfalso
          cases hV : Vlist (List.replicate a 3 ++ List.replicate b y) with
          | nil => unfold vCount at hp; rw [hV] at hp; simp at hp
          | cons k ks =>
            have hk : k ∈ Vlist (List.replicate a 3 ++ List.replicate b y) := by simp [hV]
            rw [mem_Vlist, ← headD_eq_getElem0, headD_replicate_append a 3 ha] at hk
            have hgap : (List.replicate a 3 ++ List.replicate b y)[2 * k]?.getD 0 ≥
                (List.replicate a 3 ++ List.replicate b y)[2 * k - 1]?.getD 0 + k := by
              rcases hk.2.2.2 with hEq | h
              · simp at hEq; omega
              · exact h
            rw [getElem?_blocks2_lo a b 3 y (2 * k) (by omega),
                getElem?_blocks2_lo a b 3 y (2 * k - 1) (by omega)] at hgap
            omega
        · omega
      have hbd := sum_map_le_of_bound S deficit 4 (fun π hπ => by
        simp only [S, L3_23, List.mem_filter, decide_eq_true_eq] at hπ
        have hp := hL3_props π hπ.1.1
        unfold deficit fibreVal; rw [hp.2.1, hπ.2]; omega)
      change (S.map deficit).sum ≤ 16 * m
      omega
    · -- distinctCount = 3: vCount = 2 (both 1 and 2 in Vlist!), deficit = 8 - 6 = 2!
      let S := L3_23.filter (fun π => !decide (distinctCount π = 2))
      have hS_nd : S.Nodup := (hL3_nd.filter _).filter _
      have hS_props : ∀ π ∈ S, ∃ y z a b c, 3 < y ∧ y < z ∧ a ≥ 1 ∧ b ≥ 1 ∧ c ≥ 1 ∧
          a ≤ 2 ∧ a + b ≤ 4 ∧
          π = List.replicate a 3 ++ List.replicate b y ++ List.replicate c z ∧
          3 * a + b * y + c * z = m ∧
          ((a = 1 ∧ b = 1 ∧ c = 2) ∨ (a = 2 ∧ b = 1 ∧ c = 1) ∨ (a = 2 ∧ b = 2)) := by
        intro π hπ
        simp only [S, L3_23, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not] at hπ
        have hp := hL3_props π hπ.1.1
        have hm := mem_P_ge2_inc.1 hp.1
        have hne : dedupSorted π ≠ [] := by
          cases hπ0 : π with
          | nil => rw [hπ0] at hp; simp at hp
          | cons u t => intro hn; have := mem_dedupSorted.2 (show u ∈ u :: t by simp); rw [hn] at this; simp at this
        have hd3 : distinctCount π = 3 := by
          have hpos : 0 < distinctCount π := by unfold distinctCount; cases h : dedupSorted π with | nil => exact absurd h hne | cons _ _ => simp
          omega
        have hv2 : vCount π = 2 := by
          have hdef : 4 * vCount π > 2 * 3 := by
            have := (List.mem_filter.1 hπ.1.1).2
            rw [decide_eq_true_eq] at this
            unfold deficit fibreVal at this; rw [hp.2.1, hd3] at this; omega
          omega
        -- Since Vlist π ⊆ [1, 2] and has length 2 and is Nodup, both 1 and 2 are in Vlist π!
        have h12 : 1 ∈ Vlist π ∧ 2 ∈ Vlist π := by
          have hsub : ∀ k ∈ Vlist π, k = 1 ∨ k = 2 := by
            intro k hk; rw [mem_Vlist, ← headD_eq_getElem0, hp.2.1] at hk; omega
          have h1m : 1 ∈ Vlist π := by
            by_cases h1 : 1 ∈ Vlist π
            · exact h1
            · exfalso
              have hle := length_le_of_nodup_subset (nodup_Vlist π) (fun k hk => by
                rcases hsub k hk with rfl | rfl
                · exact absurd hk h1
                · exact show 2 ∈ [2] by simp)
              unfold vCount at hv2; simp at hle; omega
          have h2m : 2 ∈ Vlist π := by
            by_cases h2 : 2 ∈ Vlist π
            · exact h2
            · exfalso
              have hle := length_le_of_nodup_subset (nodup_Vlist π) (fun k hk => by
                rcases hsub k hk with rfl | rfl
                · exact show 1 ∈ [1] by simp
                · exact absurd hk h2)
              unfold vCount at hv2; simp at hle; omega
          exact ⟨h1m, h2m⟩
        obtain ⟨x, y, z, a, b, c, hxy, hyz, ha, hb, hc, rfl⟩ := eq_three_blocks_of_distinctCount_three π hm.1 hd3
        have hx : x = 3 := by rw [List.append_assoc, headD_replicate_append a x ha] at hp; exact hp.2.1
        subst hx
        have h1v := mem_Vlist.1 h12.1
        have h2v := mem_Vlist.1 h12.2
        have ha2 : a ≤ 2 := by
          by_cases ha3 : a ≥ 3
          · have hgap : (List.replicate a 3 ++ List.replicate b y ++ List.replicate c z)[2]?.getD 0 ≥
                (List.replicate a 3 ++ List.replicate b y ++ List.replicate c z)[1]?.getD 0 + 1 := by
              rcases h1v.2.2.2 with hEq | h
              · simp at hEq; omega
              · exact h
            rw [getElem?_blocks3_le_a a b c 3 y z 2 (by omega),
                getElem?_blocks3_le_a a b c 3 y z 1 (by omega)] at hgap; omega
          · omega
        have hab4 : a + b ≤ 4 := by
          by_cases h5 : a + b ≥ 5
          · have hgap : (List.replicate a 3 ++ List.replicate b y ++ List.replicate c z)[4]?.getD 0 ≥
                (List.replicate a 3 ++ List.replicate b y ++ List.replicate c z)[3]?.getD 0 + 2 := by
              rcases h2v.2.2.2 with hEq | h
              · simp at hEq; omega
              · exact h
            rw [getElem?_blocks3_mid a b c 3 y z 4 (by omega) (by omega),
                getElem?_blocks3_mid a b c 3 y z 3 (by omega) (by omega)] at hgap; omega
          · omega
        have hsum := hm.2.2
        rw [List.sum_append, List.sum_append, sum_replicate, sum_replicate, sum_replicate] at hsum
        refine ⟨y, z, a, b, c, hxy, hyz, ha, hb, hc, ha2, hab4, rfl, by omega, ?_⟩
        by_cases ha1 : a = 1
        · subst ha1
          -- 1 ∈ Vlist forces b = 1 (else [1] = y and [2] = y)
          have hb1 : b = 1 := by
            by_cases hb2 : b ≥ 2
            · have hgap : (List.replicate 1 3 ++ List.replicate b y ++ List.replicate c z)[2]?.getD 0 ≥
                  (List.replicate 1 3 ++ List.replicate b y ++ List.replicate c z)[1]?.getD 0 + 1 := by
                rcases h1v.2.2.2 with hEq | h
                · simp at hEq; omega
                · exact h
              rw [getElem?_blocks3_mid 1 b c 3 y z 2 (by omega) (by omega),
                  getElem?_blocks3_mid 1 b c 3 y z 1 (by omega) (by omega)] at hgap; omega
            · omega
          subst hb1
          -- 2 ∈ Vlist forces 1 + 1 + c = 4 (else [3] = z and [4] = z)
          have hc2 : c = 2 := by
            by_cases hc3 : c ≥ 3
            · have hgap : (List.replicate 1 3 ++ List.replicate 1 y ++ List.replicate c z)[4]?.getD 0 ≥
                  (List.replicate 1 3 ++ List.replicate 1 y ++ List.replicate c z)[3]?.getD 0 + 2 := by
                rcases h2v.2.2.2 with hEq | h
                · simp at hEq; omega
                · exact h
              rw [getElem?_blocks3_hi 1 1 c 3 y z 4 (by omega) (by omega),
                  getElem?_blocks3_hi 1 1 c 3 y z 3 (by omega) (by omega)] at hgap; omega
            · simp at h2v; omega
          exact Or.inl ⟨rfl, rfl, hc2⟩
        · have ha_eq : a = 2 := by omega
          subst ha_eq
          by_cases hb1 : b = 1
          · subst hb1
            -- 2 ∈ Vlist forces 2 + 1 + c = 4 (else [3] = z and [4] = z)
            have hc1 : c = 1 := by
              by_cases hc2 : c ≥ 2
              · have hgap : (List.replicate 2 3 ++ List.replicate 1 y ++ List.replicate c z)[4]?.getD 0 ≥
                    (List.replicate 2 3 ++ List.replicate 1 y ++ List.replicate c z)[3]?.getD 0 + 2 := by
                  rcases h2v.2.2.2 with hEq | h
                  · simp at hEq; omega
                  · exact h
                rw [getElem?_blocks3_hi 2 1 c 3 y z 4 (by omega) (by omega),
                    getElem?_blocks3_hi 2 1 c 3 y z 3 (by omega) (by omega)] at hgap; omega
              · simp at h2v; omega
            exact Or.inr (Or.inl ⟨rfl, rfl, hc1⟩)
          · exact Or.inr (Or.inr ⟨rfl, by omega⟩)
      -- Count S: map π ↦ (if a=1 then (0,y,0) else if b=1 then (1,y,0) else (2,y,z))!
      -- Even simpler: map π ↦ (π[1]?.getD 0, π[2]?.getD 0, π.reverse.headD 0) or just bound S.length ≤ m*m + 2*m!
      have hlen_S : S.length ≤ m * m + 2 * m := by
        let key : List Nat → Nat × Nat × Nat := fun π =>
          if π[1]?.getD 0 ≠ 3 then (0, π[1]?.getD 0, 0)
          else if π[3]?.getD 0 ≠ π[2]?.getD 0 then (1, π[2]?.getD 0, 0)
          else (2, π[2]?.getD 0, π.reverse.headD 0)
        let target :=
          (List.range m).map (fun y => (0, y, 0)) ++
          (List.range m).map (fun y => (1, y, 0)) ++
          (List.range m).flatMap (fun y => (divList (m - 6 - 2 * y)).map (fun z => (2, y, z)))
        have htarget_len : target.length ≤ m * m + 2 * m := by
          simp only [target, List.length_append, List.length_map, List.length_range, length_flatMap]
          have h1 := sum_map_le (List.range m) (fun y => (divList (m - 6 - 2 * y)).length) (fun _ => m)
            (fun y _ => by have := divCount_le_self (m - 6 - 2 * y); unfold divCount at this; omega)
          rw [sum_map_const, List.length_range] at h1; omega
        have hkey_1 : ∀ y z, 3 < y → y < z →
            key (List.replicate 1 3 ++ List.replicate 1 y ++ List.replicate 2 z) = (0, y, 0) := by
          intro y z hy hz; simp only [key, List.replicate]; simp; omega
        have hkey_2 : ∀ y z, 3 < y → y < z →
            key (List.replicate 2 3 ++ List.replicate 1 y ++ List.replicate 1 z) = (1, y, 0) := by
          intro y z hy hz; simp only [key, List.replicate]; simp; omega
        have hkey_3 : ∀ y z c, 3 < y → y < z → c ≥ 1 →
            key (List.replicate 2 3 ++ List.replicate 2 y ++ List.replicate c z) = (2, y, z) := by
          intro y z c hy hz hc
          have hlast : (List.replicate 2 3 ++ List.replicate 2 y ++ List.replicate c z).reverse.headD 0 = z := by
            rw [List.reverse_append, List.reverse_replicate]
            cases c with | zero => omega | succ _ => rfl
          have h1 : (List.replicate 2 3 ++ List.replicate 2 y ++ List.replicate c z)[1]?.getD 0 = 3 :=
            getElem?_blocks3_le_a 2 2 c 3 y z 1 (by omega)
          have h2 : (List.replicate 2 3 ++ List.replicate 2 y ++ List.replicate c z)[2]?.getD 0 = y :=
            getElem?_blocks3_mid 2 2 c 3 y z 2 (by omega) (by omega)
          have h3 : (List.replicate 2 3 ++ List.replicate 2 y ++ List.replicate c z)[3]?.getD 0 = y :=
            getElem?_blocks3_mid 2 2 c 3 y z 3 (by omega) (by omega)
          simp only [key, h1, h2, h3, hlast]; simp
        have hinj : ∀ π₁ ∈ S, ∀ π₂ ∈ S, key π₁ = key π₂ → π₁ = π₂ := by
          intro π₁ h₁ π₂ h₂ heq
          obtain ⟨y₁, z₁, a₁, b₁, c₁, hy₁, hz₁, ha₁, hb₁, hc₁, _, _, rfl, hs₁, hcase₁⟩ := hS_props π₁ h₁
          obtain ⟨y₂, z₂, a₂, b₂, c₂, hy₂, hz₂, ha₂, hb₂, hc₂, _, _, rfl, hs₂, hcase₂⟩ := hS_props π₂ h₂
          rcases hcase₁ with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          rcases hcase₂ with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rw [hkey_1 y₁ z₁ hy₁ hz₁, hkey_1 y₂ z₂ hy₂ hz₂] at heq
            have hy : y₁ = y₂ := congrArg (fun p => p.2.1) heq; subst hy
            have hz : z₁ = z₂ := by omega
            rw [hz]
          · rw [hkey_1 y₁ z₁ hy₁ hz₁, hkey_2 y₂ z₂ hy₂ hz₂] at heq; simp at heq
          · rw [hkey_1 y₁ z₁ hy₁ hz₁, hkey_3 y₂ z₂ c₂ hy₂ hz₂ hc₂] at heq; simp at heq
          · rw [hkey_2 y₁ z₁ hy₁ hz₁, hkey_1 y₂ z₂ hy₂ hz₂] at heq; simp at heq
          · rw [hkey_2 y₁ z₁ hy₁ hz₁, hkey_2 y₂ z₂ hy₂ hz₂] at heq
            have hy : y₁ = y₂ := congrArg (fun p => p.2.1) heq; subst hy
            have hz : z₁ = z₂ := by omega
            rw [hz]
          · rw [hkey_2 y₁ z₁ hy₁ hz₁, hkey_3 y₂ z₂ c₂ hy₂ hz₂ hc₂] at heq; simp at heq
          · rw [hkey_3 y₁ z₁ c₁ hy₁ hz₁ hc₁, hkey_1 y₂ z₂ hy₂ hz₂] at heq; simp at heq
          · rw [hkey_3 y₁ z₁ c₁ hy₁ hz₁ hc₁, hkey_2 y₂ z₂ hy₂ hz₂] at heq; simp at heq
          · rw [hkey_3 y₁ z₁ c₁ hy₁ hz₁ hc₁, hkey_3 y₂ z₂ c₂ hy₂ hz₂ hc₂] at heq
            have hy : y₁ = y₂ := congrArg (fun p => p.2.1) heq
            have hz : z₁ = z₂ := congrArg (fun p => p.2.2) heq
            subst hy hz
            have hc : c₁ = c₂ := Nat.eq_of_mul_eq_mul_right (by omega : 0 < z₁) (by omega : c₁ * z₁ = c₂ * z₁)
            rw [hc]
        have hsub : ∀ p ∈ S.map key, p ∈ target := by
          intro p hp; rw [List.mem_map] at hp; obtain ⟨π, hπ, rfl⟩ := hp
          obtain ⟨y, z, a, b, c, hy, hz, ha, hb, hc, _, _, rfl, hs, hcase⟩ := hS_props π hπ
          rcases hcase with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rw [hkey_1 y z hy hz]
            simp only [target, List.mem_append, List.mem_map, List.mem_range]
            left; left; exact ⟨y, by omega, rfl⟩
          · rw [hkey_2 y z hy hz]
            simp only [target, List.mem_append, List.mem_map, List.mem_range]
            left; right; exact ⟨y, by omega, rfl⟩
          · rw [hkey_3 y z c hy hz hc]
            simp only [target, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range, mem_divList]
            right
            have hcz : c * z ≥ z := by have := Nat.mul_le_mul_right z hc; omega
            refine ⟨y, by omega, z, ⟨by omega, by omega, ?_⟩, rfl⟩
            rw [show m - 6 - 2 * y = c * z by omega, Nat.mul_mod_left]
        have hle := length_le_of_nodup_subset (nodup_map_of_injOn hS_nd hinj) hsub
        simp only [List.length_map] at hle
        exact Nat.le_trans hle htarget_len
      have hbd := sum_map_le_of_bound S deficit 2 (fun π hπ => by
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hS_props π hπ
        simp only [S, L3_23, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not] at hπ
        have hp := hL3_props π hπ.1.1
        have hne : dedupSorted π ≠ [] := by
          cases hπ0 : π with
          | nil => rw [hπ0] at hp; simp at hp
          | cons u t => intro hn; have := mem_dedupSorted.2 (show u ∈ u :: t by simp); rw [hn] at this; simp at this
        have hd3 : distinctCount π = 3 := by
          have hpos : 0 < distinctCount π := by unfold distinctCount; cases h : dedupSorted π with | nil => exact absurd h hne | cons _ _ => simp
          omega
        unfold deficit fibreVal; rw [hp.2.1, hd3]; omega)
      change (S.map deficit).sum ≤ 2 * m * m + 8 * m
      have h2mm : 2 * (m * m) = 2 * m * m := (Nat.mul_assoc 2 m m).symm
      omega

theorem deficit_z4_le (m : Nat) :
    (((P_ge2_inc m).filter (fun π => decide (π.headD 0 = 4 ∧ deficit π > 0))).map deficit).sum ≤
    24 * m + 3 := by
  let L4 := (P_ge2_inc m).filter (fun π => decide (π.headD 0 = 4 ∧ deficit π > 0))
  have hL4_nd : L4.Nodup := (nodup_P_ge2_inc m).filter _
  have hL4_props : ∀ π ∈ L4, π ∈ P_ge2_inc m ∧ π.headD 0 = 4 ∧ vCount π ≤ 3 ∧
      1 ≤ vCount π ∧ distinctCount π ≤ 3 ∧ deficit π ≤ 3 := by
    intro π hπ
    simp only [L4, List.mem_filter, decide_eq_true_eq] at hπ
    have hv_le : vCount π ≤ 3 := by have := vCount_le_head_sub_one π; omega
    have hv_d := vCount_le_distinctCount π (mem_P_ge2_inc.1 hπ.1).1
    have hdef : 4 * vCount π > (π.headD 0 - 1) * distinctCount π := by
      unfold deficit fibreVal at hπ; omega
    rw [hπ.2.1] at hdef
    refine ⟨hπ.1, hπ.2.1, hv_le, by omega, by omega, ?_⟩
    unfold deficit fibreVal; rw [hπ.2.1]; omega
  apply sum_map_split L4 (fun π => decide (distinctCount π = 1)) deficit 3 (24 * m) _ (by omega)
  · have hlen : (L4.filter (fun π => decide (distinctCount π = 1))).length ≤ 1 := by
      have h1 := count_fixed_head_d1 m 4 (by omega)
      have hle := length_le_of_nodup_subset
        (l₁ := L4.filter (fun π => decide (distinctCount π = 1)))
        (l₂ := (P_ge2_inc m).filter (fun π => decide (π.headD 0 = 4 ∧ distinctCount π = 1)))
        (hL4_nd.filter _) (fun π hπ => by
        simp only [L4, List.mem_filter, decide_eq_true_eq] at hπ ⊢
        exact ⟨hπ.1.1, hπ.1.2.1, hπ.2⟩)
      omega
    have hbd := sum_map_le_of_bound (L4.filter (fun π => decide (distinctCount π = 1))) deficit 3
      (fun π hπ => (hL4_props π (List.mem_filter.1 hπ).1).2.2.2.2.2)
    omega
  · let L4_23 := L4.filter (fun π => !decide (distinctCount π = 1))
    apply sum_map_split L4_23 (fun π => decide (distinctCount π = 2)) deficit (18 * m) (6 * m) _ (by omega)
    · -- distinctCount = 2: mult(4) ≤ 6 (since vCount ≥ 1), deficit ≤ 3 → ≤ 18*m
      let S := L4_23.filter (fun π => decide (distinctCount π = 2))
      have hlen : S.length ≤ 6 * m := by
        apply count_fixed_head_d2_bdd m 4 6 (by omega) S ((hL4_nd.filter _).filter _)
        intro π hπ
        simp only [S, L4_23, List.mem_filter, decide_eq_true_eq] at hπ
        have hp := hL4_props π hπ.1.1
        refine ⟨hp.1, hp.2.1, hπ.2, ?_⟩
        obtain ⟨x, y, a, b, hxy, ha, hb, rfl⟩ :=
          eq_two_blocks_of_distinctCount_two π (mem_P_ge2_inc.1 hp.1).1 hπ.2
        have hx : x = 4 := by rw [headD_replicate_append a x ha] at hp; exact hp.2.1
        subst hx
        have hfilt : (List.replicate a 4 ++ List.replicate b y).filter (fun u => u == 4) = List.replicate a 4 := by
          rw [List.filter_append]
          have hf1 : (List.replicate a 4).filter (fun u => u == 4) = List.replicate a 4 := by
            rw [List.filter_eq_self]; intro u hu; rw [List.mem_replicate] at hu; simp [hu.2]
          have hf2 : (List.replicate b y).filter (fun u => u == 4) = [] := by
            rw [List.filter_eq_nil_iff]; intro u hu; rw [List.mem_replicate] at hu; simp; omega
          rw [hf1, hf2, List.append_nil]
        rw [hfilt, List.length_replicate]
        by_cases ha7 : a ≥ 7
        · exfalso
          cases hV : Vlist (List.replicate a 4 ++ List.replicate b y) with
          | nil => unfold vCount at hp; rw [hV] at hp; simp at hp
          | cons k ks =>
            have hk : k ∈ Vlist (List.replicate a 4 ++ List.replicate b y) := by simp [hV]
            rw [mem_Vlist, ← headD_eq_getElem0, headD_replicate_append a 4 ha] at hk
            have hgap : (List.replicate a 4 ++ List.replicate b y)[2 * k]?.getD 0 ≥
                (List.replicate a 4 ++ List.replicate b y)[2 * k - 1]?.getD 0 + k := by
              rcases hk.2.2.2 with hEq | h
              · simp at hEq; omega
              · exact h
            rw [getElem?_blocks2_lo a b 4 y (2 * k) (by omega),
                getElem?_blocks2_lo a b 4 y (2 * k - 1) (by omega)] at hgap
            omega
        · omega
      have hbd := sum_map_le_of_bound S deficit 3 (fun π hπ => (hL4_props π (List.mem_filter.1 (List.mem_filter.1 hπ).1).1).2.2.2.2.2)
      change (S.map deficit).sum ≤ 18 * m
      omega
    · -- distinctCount = 3: vCount = 3 (1, 2, 3 all in Vlist!), forces π = [4, 4, y, y, z, z], ≤ m lists, deficit 3 → ≤ 3*m ≤ 6*m!
      let S := L4_23.filter (fun π => !decide (distinctCount π = 2))
      have hS_nd : S.Nodup := (hL4_nd.filter _).filter _
      have hshape : ∀ π ∈ S, ∃ y z, 4 < y ∧ y < z ∧ π = [4, 4, y, y, z, z] ∧ 8 + 2 * y + 2 * z = m := by
        intro π hπ
        simp only [S, L4_23, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not] at hπ
        have hp := hL4_props π hπ.1.1
        have hm := mem_P_ge2_inc.1 hp.1
        have hne : dedupSorted π ≠ [] := by
          cases hπ0 : π with
          | nil => rw [hπ0] at hp; simp at hp
          | cons u t => intro hn; have := mem_dedupSorted.2 (show u ∈ u :: t by simp); rw [hn] at this; simp at this
        have hd3 : distinctCount π = 3 := by
          have hpos : 0 < distinctCount π := by unfold distinctCount; cases h : dedupSorted π with | nil => exact absurd h hne | cons _ _ => simp
          omega
        have hv3 : vCount π = 3 := by
          have hdef : 4 * vCount π > 3 * 3 := by
            have := (List.mem_filter.1 hπ.1.1).2
            rw [decide_eq_true_eq] at this
            unfold deficit fibreVal at this; rw [hp.2.1, hd3] at this; omega
          omega
        have h123 : 1 ∈ Vlist π ∧ 2 ∈ Vlist π ∧ 3 ∈ Vlist π := by
          have hsub : ∀ k ∈ Vlist π, k = 1 ∨ k = 2 ∨ k = 3 := by
            intro k hk; rw [mem_Vlist, ← headD_eq_getElem0, hp.2.1] at hk; omega
          have hmem_of : ∀ target ∈ [1, 2, 3], target ∈ Vlist π := by
            intro target ht
            by_cases htm : target ∈ Vlist π
            · exact htm
            · exfalso
              have hle := length_le_of_nodup_subset (nodup_Vlist π) (fun k hk => by
                have hk_in : k ∈ [1, 2, 3] := by rcases hsub k hk with rfl | rfl | rfl <;> simp
                have hne : k ≠ target := fun heq => htm (heq ▸ hk)
                exact (List.mem_erase_of_ne hne).2 hk_in)
              have herase_len : ([1, 2, 3].erase target).length = 2 := by
                simp at ht; rcases ht with rfl | rfl | rfl <;> rfl
              unfold vCount at hv3; omega
          exact ⟨hmem_of 1 (by simp), hmem_of 2 (by simp), hmem_of 3 (by simp)⟩
        obtain ⟨x, y, z, a, b, c, hxy, hyz, ha, hb, hc, rfl⟩ := eq_three_blocks_of_distinctCount_three π hm.1 hd3
        have hx : x = 4 := by rw [List.append_assoc, headD_replicate_append a x ha] at hp; exact hp.2.1
        subst hx
        have h1v := mem_Vlist.1 h123.1
        have h2v := mem_Vlist.1 h123.2.1
        have h3v := mem_Vlist.1 h123.2.2
        -- 1, 2, 3 ∈ Vlist with 3 distinct values forces a = 2, b = 2, c = 2!
        have ha2 : a = 2 := by
          by_cases ha3 : a ≥ 3
          · have hgap : (List.replicate a 4 ++ List.replicate b y ++ List.replicate c z)[2]?.getD 0 ≥
                (List.replicate a 4 ++ List.replicate b y ++ List.replicate c z)[1]?.getD 0 + 1 := by
              rcases h1v.2.2.2 with hEq | h; simp at hEq; omega; exact h
            rw [getElem?_blocks3_le_a a b c 4 y z 2 (by omega),
                getElem?_blocks3_le_a a b c 4 y z 1 (by omega)] at hgap; omega
          · by_cases ha1 : a = 1
            · subst ha1
              -- Then 1 ∈ Vlist forces b = 1, and then 2 ∈ Vlist forces [4] > [3] = z (impossible since only 3 values!)
              have hb1 : b = 1 := by
                by_cases hb2 : b ≥ 2
                · have hgap : (List.replicate 1 4 ++ List.replicate b y ++ List.replicate c z)[2]?.getD 0 ≥
                      (List.replicate 1 4 ++ List.replicate b y ++ List.replicate c z)[1]?.getD 0 + 1 := by
                    rcases h1v.2.2.2 with hEq | h; simp at hEq; omega; exact h
                  rw [getElem?_blocks3_mid 1 b c 4 y z 2 (by omega) (by omega),
                      getElem?_blocks3_mid 1 b c 4 y z 1 (by omega) (by omega)] at hgap; omega
                · omega
              subst hb1
              have hlen6 : 6 ≤ 1 + 1 + c := by simp at h3v; omega
              have hgap : (List.replicate 1 4 ++ List.replicate 1 y ++ List.replicate c z)[4]?.getD 0 ≥
                  (List.replicate 1 4 ++ List.replicate 1 y ++ List.replicate c z)[3]?.getD 0 + 2 := by
                rcases h2v.2.2.2 with hEq | h; simp at hEq; omega; exact h
              rw [getElem?_blocks3_hi 1 1 c 4 y z 4 (by omega) (by omega),
                  getElem?_blocks3_hi 1 1 c 4 y z 3 (by omega) (by omega)] at hgap; omega
            · omega
        subst ha2
        have hb2 : b = 2 := by
          by_cases hb3 : b ≥ 3
          · have hgap : (List.replicate 2 4 ++ List.replicate b y ++ List.replicate c z)[4]?.getD 0 ≥
                (List.replicate 2 4 ++ List.replicate b y ++ List.replicate c z)[3]?.getD 0 + 2 := by
              rcases h2v.2.2.2 with hEq | h; simp at hEq; omega; exact h
            rw [getElem?_blocks3_mid 2 b c 4 y z 4 (by omega) (by omega),
                getElem?_blocks3_mid 2 b c 4 y z 3 (by omega) (by omega)] at hgap; omega
          · by_cases hb1 : b = 1
            · subst hb1
              have hlen6 : 6 ≤ 2 + 1 + c := by simp at h3v; omega
              have hgap : (List.replicate 2 4 ++ List.replicate 1 y ++ List.replicate c z)[4]?.getD 0 ≥
                  (List.replicate 2 4 ++ List.replicate 1 y ++ List.replicate c z)[3]?.getD 0 + 2 := by
                rcases h2v.2.2.2 with hEq | h; simp at hEq; omega; exact h
              rw [getElem?_blocks3_hi 2 1 c 4 y z 4 (by omega) (by omega),
                  getElem?_blocks3_hi 2 1 c 4 y z 3 (by omega) (by omega)] at hgap; omega
            · omega
        subst hb2
        have hc2 : c = 2 := by
          by_cases hc3 : c ≥ 3
          · have hgap : (List.replicate 2 4 ++ List.replicate 2 y ++ List.replicate c z)[6]?.getD 0 ≥
                (List.replicate 2 4 ++ List.replicate 2 y ++ List.replicate c z)[5]?.getD 0 + 3 := by
              rcases h3v.2.2.2 with hEq | h; simp at hEq; omega; exact h
            rw [getElem?_blocks3_hi 2 2 c 4 y z 6 (by omega) (by omega),
                getElem?_blocks3_hi 2 2 c 4 y z 5 (by omega) (by omega)] at hgap; omega
          · simp at h3v; omega
        subst hc2
        have hsum := hm.2.2; simp at hsum
        exact ⟨y, z, hxy, hyz, rfl, by omega⟩
      have hlen_S : S.length ≤ m := by
        let key : List Nat → Nat := fun π => π[2]?.getD 0
        have hinj : ∀ π₁ ∈ S, ∀ π₂ ∈ S, key π₁ = key π₂ → π₁ = π₂ := by
          intro π₁ h₁ π₂ h₂ heq
          obtain ⟨y₁, z₁, _, _, rfl, hs₁⟩ := hshape π₁ h₁
          obtain ⟨y₂, z₂, _, _, rfl, hs₂⟩ := hshape π₂ h₂
          simp only [key] at heq; simp at heq; subst heq
          have : z₁ = z₂ := by omega
          rw [this]
        have hsub : ∀ y ∈ S.map key, y ∈ List.range m := by
          intro y hy; rw [List.mem_map] at hy; obtain ⟨π, hπ, rfl⟩ := hy
          obtain ⟨y', z', _, _, rfl, hs⟩ := hshape π hπ
          simp only [key, List.mem_range]; simp; omega
        have hle := length_le_of_nodup_subset (nodup_map_of_injOn hS_nd hinj) hsub
        simp only [List.length_map, List.length_range] at hle; exact hle
      have hbd := sum_map_le_of_bound S deficit 3 (fun π hπ => (hL4_props π (List.mem_filter.1 (List.mem_filter.1 hπ).1).1).2.2.2.2.2)
      change (S.map deficit).sum ≤ 6 * m
      omega

/-- **Lemma A4**: Total deficit is at most `5 * m^2 + 60 * m + 15`. -/
theorem total_deficit_le (m : Nat) :
    ((P_ge2_inc m).map deficit).sum ≤ 5 * m * m + 60 * m + 15 := by
  have hpos_eq : ((P_ge2_inc m).map deficit).sum =
      (((P_ge2_inc m).filter (fun π => decide (deficit π > 0))).map deficit).sum := by
    have hsplit := sum_map_filter_add (P_ge2_inc m) (fun π => decide (deficit π > 0)) deficit
    have hzero : (((P_ge2_inc m).filter (fun π => !decide (deficit π > 0))).map deficit).sum = 0 := by
      have h := sum_map_le_of_bound ((P_ge2_inc m).filter (fun π => !decide (deficit π > 0))) deficit 0
        (fun π hπ => by simp at hπ; omega)
      omega
    omega
  rw [hpos_eq]
  let Ppos := (P_ge2_inc m).filter (fun π => decide (deficit π > 0))
  have h32 : 3 * m * m + 2 * m * m = 5 * m * m := by
    rw [Nat.mul_assoc 3, Nat.mul_assoc 2, Nat.mul_assoc 5, ← Nat.add_mul 3 2 (m * m)]
  apply sum_map_split Ppos (fun π => decide (π.headD 0 = 2)) deficit (3 * m * m + 2 * m + 5) (2 * m * m + 58 * m + 10) _ (by omega)
  · have hfilt : Ppos.filter (fun π => decide (π.headD 0 = 2)) =
        (P_ge2_inc m).filter (fun π => decide (π.headD 0 = 2 ∧ deficit π > 0)) := by
      simp only [Ppos, List.filter_filter]
      congr 1
    rw [hfilt]; exact deficit_z2_le m
  · let P34 := Ppos.filter (fun π => !decide (π.headD 0 = 2))
    apply sum_map_split P34 (fun π => decide (π.headD 0 = 3)) deficit (2 * m * m + 24 * m + 4) (24 * m + 3) _ (by omega)
    · have hfilt : P34.filter (fun π => decide (π.headD 0 = 3)) =
          (P_ge2_inc m).filter (fun π => decide (π.headD 0 = 3 ∧ deficit π > 0)) := by
        simp only [P34, Ppos, List.filter_filter]
        congr 1; funext π; by_cases h1 : π.headD 0 = 3 <;> by_cases h2 : deficit π > 0 <;> simp [h2] <;> omega
      rw [hfilt]; exact deficit_z3_le m
    · have hsub : P34.filter (fun π => !decide (π.headD 0 = 3)) =
          (P_ge2_inc m).filter (fun π => decide (π.headD 0 = 4 ∧ deficit π > 0)) := by
        simp only [P34, Ppos, List.filter_filter]
        apply List.filter_congr
        intro π hπ
        have hmem := mem_P_ge2_inc.1 hπ
        by_cases hdef : deficit π > 0
        · have hz_ge2 : π.headD 0 ≥ 2 := by
            cases hπ0 : π with
            | nil =>
              have hd0 : deficit [] = 0 := by decide
              rw [hπ0] at hdef; omega
            | cons a as => exact hmem.2.1 a (by simp [hπ0])
          have hz_le4 : π.headD 0 ≤ 4 := by
            by_cases h5 : π.headD 0 ≥ 5
            · have := deficit_eq_zero_of_ge5 π hmem.1 h5; omega
            · omega
          by_cases h2 : π.headD 0 = 2
          · simp only [hdef, h2, decide_true, Bool.not_true, Bool.and_false, Bool.false_and]
            simp
          · by_cases h3 : π.headD 0 = 3
            · simp only [hdef, h3, decide_true, Bool.not_true, Bool.false_and]
              simp
            · have h4 : π.headD 0 = 4 := by omega
              simp only [hdef, h4, decide_true, Bool.and_true]
              decide
        · simp [hdef]
      rw [hsub]; exact deficit_z4_le m

/-! ## Lemma A5: Cubic Surplus Lower Bound for `m ≥ 260` -/

def triples (m : Nat) : List (List Nat) :=
  (List.range (m / 4 - 3)).flatMap (fun ix =>
    let x := ix + 4
    let cnt := (m - x + 1) / 2 - x - 1
    (List.range cnt).map (fun iy =>
      let y := x + 1 + iy
      [x, y, m - x - y]))

theorem triples_nodup (m : Nat) : (triples m).Nodup := by
  unfold triples
  apply nodup_flatMap_of List.nodup_range
  · intro ix _
    apply nodup_map_of_injOn List.nodup_range
    intro iy₁ _ iy₂ _ heq
    have := (List.cons.inj (List.cons.inj heq).2).1; omega
  · intro ix₁ _ ix₂ _ hne l hl₁ hl₂
    rw [List.mem_map] at hl₁ hl₂
    obtain ⟨_, _, rfl⟩ := hl₁
    obtain ⟨_, _, heq⟩ := hl₂
    have := (List.cons.inj heq).1; omega

theorem triples_subset_P_ge2 (m : Nat) (hm : m ≥ 20) :
    ∀ π ∈ triples m, π ∈ P_ge2_inc m := by
  intro π hπ
  unfold triples at hπ
  rw [List.mem_flatMap] at hπ
  obtain ⟨ix, hix, hπ⟩ := hπ
  rw [List.mem_range] at hix
  rw [List.mem_map] at hπ
  obtain ⟨iy, hiy, rfl⟩ := hπ
  rw [List.mem_range] at hiy
  rw [mem_P_ge2_inc]
  refine ⟨?_, ?_, ?_⟩
  · simp; omega
  · intro u hu; simp at hu; rcases hu with rfl | rfl | rfl <;> omega
  · simp; omega

theorem surplus_triple (x y z : Nat) (hx : x ≥ 4) (hxy : x < y) (hyz : y < z) :
    surplus [x, y, z] = 3 * x - 7 := by
  have hd : distinctCount [x, y, z] = 3 := by
    simp only [distinctCount, dedupSorted, ite_eq_right (by omega : x ≠ y), ite_eq_right (by omega : y ≠ z),
      List.length_cons, List.length_nil]
  have hv : vCount [x, y, z] = 1 := by
    unfold vCount Vlist isValidK
    have h1 : ([x, y, z].length / 2 + 1) = 2 := by simp
    rw [h1]
    have hrange : List.range 2 = [0, 1] := rfl
    rw [hrange]
    simp only [List.filter_cons, List.filter_nil]
    have hc0 : decide (1 ≤ 0 ∧ 2 * 0 ≤ 3 ∧ [x, y, z][0]?.getD 0 ≥ 0 + 1 ∧
        (2 * 0 = 3 ∨ [x, y, z][2 * 0]?.getD 0 ≥ [x, y, z][2 * 0 - 1]?.getD 0 + 0)) = false := by
      simp
    have hc1 : decide (1 ≤ 1 ∧ 2 * 1 ≤ 3 ∧ [x, y, z][0]?.getD 0 ≥ 1 + 1 ∧
        (2 * 1 = 3 ∨ [x, y, z][2 * 1]?.getD 0 ≥ [x, y, z][2 * 1 - 1]?.getD 0 + 1)) = true := by
      simp; omega
    simp only [List.length_cons, List.length_nil, hc0, hc1, Bool.false_eq_true, ite_false, ite_true]
  unfold surplus fibreVal
  rw [hd, hv]
  simp; omega

theorem sum_range_id (n : Nat) : 2 * ((List.range n).map (fun i => i)).sum = n * (n - 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, Nat.mul_add, ih]
    cases k with
    | zero => simp
    | succ k' =>
      simp only [Nat.add_sub_cancel, Nat.add_mul, Nat.mul_add]; omega

theorem sum_range_sq (n : Nat) :
    6 * ((List.range n).map (fun i => i * i)).sum = (n - 1) * n * (2 * n - 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, Nat.mul_add, ih]
    cases k with
    | zero => simp
    | succ k' =>
      simp only [Nat.add_sub_cancel]
      have h1 : k' * (k' + 1) * (2 * (k' + 1) - 1) + 6 * ((k' + 1) * (k' + 1)) =
          (k' + 1) * (k' + 1 + 1) * (2 * (k' + 1 + 1) - 1) := by
        have ha : 2 * (k' + 1) - 1 = 2 * k' + 1 := by omega
        have hb : 2 * (k' + 1 + 1) - 1 = 2 * k' + 3 := by omega
        rw [ha, hb]
        have hfac : k' * (2 * k' + 1) + 6 * (k' + 1) = (k' + 2) * (2 * k' + 3) := by
          simp only [Nat.add_mul, Nat.mul_add]; omega
        calc k' * (k' + 1) * (2 * k' + 1) + 6 * ((k' + 1) * (k' + 1))
            = (k' + 1) * (k' * (2 * k' + 1)) + (k' + 1) * (6 * (k' + 1)) := by
              congr 1 <;> ac_rfl
          _ = (k' + 1) * (k' * (2 * k' + 1) + 6 * (k' + 1)) := (Nat.mul_add _ _ _).symm
          _ = (k' + 1) * ((k' + 2) * (2 * k' + 3)) := by rw [hfac]
          _ = (k' + 1) * (k' + 1 + 1) * (2 * k' + 3) := by rw [← Nat.mul_assoc]
      omega

theorem cubic_ge_quad (N : Nat) (hN : N ≥ 62) :
    18 * (N * (N - 1) * (N - 4)) + 120 * (N * (N - 1)) ≥
    12 * (5 * (4 * N + 15) * (4 * N + 15) + 60 * (4 * N + 15) + 15) := by
  have h1 : 18 * (N * (N - 1) * (N - 4)) ≥ 18 * 58 * (N * (N - 1)) := by
    calc 18 * 58 * (N * (N - 1))
        = 18 * (N * (N - 1) * 58) := by rw [Nat.mul_assoc 18 58, Nat.mul_comm 58 (N * (N - 1))]
      _ ≤ 18 * (N * (N - 1) * (N - 4)) := Nat.mul_le_mul_left 18 (Nat.mul_le_mul_left (N * (N - 1)) (by omega))
  have hL : 97 * (N * (N - 1)) + 97 * N = 97 * (N * N) := by
    rw [← Nat.mul_add]
    congr 1
    calc N * (N - 1) + N = N * (N - 1) + N * 1 := by rw [Nat.mul_one]
      _ = N * (N - 1 + 1) := (Nat.mul_add N (N - 1) 1).symm
      _ = N * N := by rw [show N - 1 + 1 = N by omega]
  have hsq : (4 * N + 15) * (4 * N + 15) = 16 * (N * N) + 120 * N + 225 := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
    have h16 : (4 * N) * (4 * N) = 16 * (N * N) := by
      calc (4 * N) * (4 * N) = 4 * (N * (4 * N)) := Nat.mul_assoc 4 N (4 * N)
        _ = 4 * (4 * (N * N)) := by rw [Nat.mul_left_comm N 4 N]
        _ = (4 * 4) * (N * N) := (Nat.mul_assoc 4 4 (N * N)).symm
    have h60a : 4 * N * 15 = 60 * N := by rw [Nat.mul_right_comm]
    have h60b : 15 * (4 * N) = 60 * N := by rw [← Nat.mul_assoc]
    rw [h16, h60a, h60b]; omega
  have h17 : 17 * (N * N) ≥ 1054 * N := by
    have : 17 * N ≥ 1054 := by omega
    calc 1054 * N ≤ (17 * N) * N := Nat.mul_le_mul_right N this
      _ = 17 * (N * N) := Nat.mul_assoc 17 N N
  rw [Nat.mul_assoc 5 (4 * N + 15) (4 * N + 15), hsq]
  omega

theorem poly_step_ge (m N : Nat) (hN : N ≥ 62) (hm_lo : m ≥ 4 * N + 12) (hm_hi : m ≤ 4 * N + 15) :
    30 * (m - 16) * N + 3 * (3 * m - 63) * (N * (N - 1)) ≥
    9 * ((N - 1) * N * (2 * N - 1)) + 12 * (5 * m * m + 60 * m + 15) := by
  have hL1 : 3 * (3 * m - 63) * (N * (N - 1)) ≥
      9 * ((N - 1) * N * (2 * N - 1)) + 18 * (N * (N - 1) * (N - 4)) := by
    have h1 : 9 * ((N - 1) * N * (2 * N - 1)) = 9 * (2 * N - 1) * (N * (N - 1)) := by
      rw [Nat.mul_comm (N - 1) N, ← Nat.mul_assoc, Nat.mul_right_comm 9 (N * (N - 1)) (2 * N - 1)]
    have h2 : 18 * (N * (N - 1) * (N - 4)) = 18 * (N - 4) * (N * (N - 1)) := by
      rw [← Nat.mul_assoc, Nat.mul_right_comm 18 (N * (N - 1)) (N - 4)]
    rw [h1, h2, ← Nat.add_mul]
    apply Nat.mul_le_mul_right
    omega
  have hR_ub : 12 * (5 * m * m + 60 * m + 15) ≤
      12 * (5 * (4 * N + 15) * (4 * N + 15) + 60 * (4 * N + 15) + 15) := by
    apply Nat.mul_le_mul_left
    have hsq : m * m ≤ (4 * N + 15) * (4 * N + 15) := Nat.mul_le_mul hm_hi hm_hi
    have h5 : 5 * m * m ≤ 5 * (4 * N + 15) * (4 * N + 15) := by
      rw [Nat.mul_assoc 5 m m, Nat.mul_assoc 5 (4 * N + 15) (4 * N + 15)]
      exact Nat.mul_le_mul_left 5 hsq
    omega
  have hL2 : 30 * (m - 16) * N ≥ 120 * (N * (N - 1)) := by
    have : 30 * (m - 16) ≥ 120 * (N - 1) := by omega
    calc 120 * (N * (N - 1)) = 120 * (N - 1) * N := by rw [Nat.mul_comm N (N - 1), ← Nat.mul_assoc]
      _ ≤ 30 * (m - 16) * N := Nat.mul_le_mul_right N this
  have hcmp := cubic_ge_quad N hN
  omega

theorem sum_triples_surplus_ge (m : Nat) (hm : m ≥ 260) :
    ((triples m).map surplus).sum ≥ 5 * m * m + 60 * m + 15 := by
  let K := m / 4
  have hK : K ≥ 65 := by omega
  have hK_eq : m / 4 - 3 = K - 3 := rfl
  have hflat : ∀ (xs : List Nat) (f : Nat → List (List Nat)),
      ((xs.flatMap f).map surplus).sum = (xs.map (fun ix => ((f ix).map surplus).sum)).sum := by
    intro xs f; induction xs with
    | nil => simp
    | cons a t ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]
  unfold triples
  rw [hflat]
  have hinner : ((List.range (m / 4 - 3)).map (fun ix =>
      (((List.range ((m - (ix + 4) + 1) / 2 - (ix + 4) - 1)).map
        (fun iy => [ix + 4, ix + 4 + 1 + iy, m - (ix + 4) - (ix + 4 + 1 + iy)])).map surplus).sum)).sum ≥
      ((List.range (K - 3)).map (fun ix =>
        (3 * (ix + 4) - 7) * ((m - 3 * (ix + 4) - 3) / 2))).sum := by
    rw [hK_eq]
    apply sum_map_le
    intro ix hix
    rw [List.mem_range] at hix
    rw [List.map_map]
    have hcongr : (List.range ((m - (ix + 4) + 1) / 2 - (ix + 4) - 1)).map
        (surplus ∘ fun iy => [ix + 4, ix + 4 + 1 + iy, m - (ix + 4) - (ix + 4 + 1 + iy)]) =
        (List.range ((m - (ix + 4) + 1) / 2 - (ix + 4) - 1)).map (fun _ => 3 * (ix + 4) - 7) := by
      apply List.map_congr_left
      intro iy hiy
      rw [List.mem_range] at hiy
      exact surplus_triple (ix + 4) (ix + 4 + 1 + iy) (m - (ix + 4) - (ix + 4 + 1 + iy))
        (by omega) (by omega) (by omega)
    rw [hcongr, sum_map_const, List.length_range]
    exact Nat.mul_le_mul_left _ (by omega)
  have hmul2 : 2 * ((List.range (K - 3)).map (fun ix =>
      (3 * (ix + 4) - 7) * ((m - 3 * (ix + 4) - 3) / 2))).sum ≥
      ((List.range (K - 3)).map (fun ix => (3 * (ix + 4) - 7) * (m - 3 * (ix + 4) - 4))).sum := by
    rw [← sum_map_mul_left]
    apply sum_map_le
    intro ix hix
    rw [List.mem_range] at hix
    have h1 : 2 * ((m - 3 * (ix + 4) - 3) / 2) ≥ m - 3 * (ix + 4) - 4 := by omega
    calc (3 * (ix + 4) - 7) * (m - 3 * (ix + 4) - 4)
        ≤ (3 * (ix + 4) - 7) * (2 * ((m - 3 * (ix + 4) - 3) / 2)) := Nat.mul_le_mul_left _ h1
      _ = 2 * ((3 * (ix + 4) - 7) * ((m - 3 * (ix + 4) - 3) / 2)) := by rw [Nat.mul_left_comm]
  let N := K - 3
  have hN : N ≥ 62 := by omega
  have hexpand : ((List.range N).map (fun ix => (3 * (ix + 4) - 7) * (m - 3 * (ix + 4) - 4))).sum +
      9 * ((List.range N).map (fun ix => ix * ix)).sum =
      5 * (m - 16) * N + (3 * m - 63) * ((List.range N).map (fun ix => ix)).sum := by
    rw [← sum_map_mul_left, ← sum_map_add, ← sum_map_mul_left]
    have hconst : 5 * (m - 16) * N = ((List.range N).map (fun _ => 5 * (m - 16))).sum := by
      rw [sum_map_const, List.length_range]
    rw [hconst, ← sum_map_add]
    congr 1
    apply List.map_congr_left
    intro ix hix
    rw [List.mem_range] at hix
    have h1 : 3 * (ix + 4) - 7 = 3 * ix + 5 := by omega
    have h2 : m - 3 * (ix + 4) - 4 = (m - 16) - 3 * ix := by omega
    rw [h1, h2]
    have h3ix : 3 * ix ≤ m - 16 := by omega
    have hmul : (3 * ix + 5) * (m - 16 - 3 * ix) + (3 * ix + 5) * (3 * ix) = (3 * ix + 5) * (m - 16) := by
      rw [← Nat.mul_add, show m - 16 - 3 * ix + 3 * ix = m - 16 by omega]
    have hsq : (3 * ix + 5) * (3 * ix) = 9 * (ix * ix) + 15 * ix := by
      rw [Nat.add_mul]
      have : (3 * ix) * (3 * ix) = 9 * (ix * ix) := by
        calc (3 * ix) * (3 * ix) = 3 * (ix * (3 * ix)) := Nat.mul_assoc _ _ _
          _ = 3 * (3 * (ix * ix)) := by rw [Nat.mul_left_comm ix 3 ix]
          _ = 9 * (ix * ix) := by rw [← Nat.mul_assoc]
      rw [this]; omega
    have hrhs : (3 * ix + 5) * (m - 16) = 5 * (m - 16) + 3 * (m - 16) * ix := by
      rw [Nat.add_mul, Nat.mul_comm (3 * ix) (m - 16), ← Nat.mul_assoc, Nat.mul_comm (m - 16) 3]; omega
    have h3m : 3 * (m - 16) * ix = (3 * m - 63) * ix + 15 * ix := by
      rw [← Nat.add_mul]; congr 1; omega
    omega
  have hs1 := sum_range_id N
  have hs2 := sum_range_sq N
  have h6 : 6 * ((List.range N).map (fun ix => (3 * (ix + 4) - 7) * (m - 3 * (ix + 4) - 4))).sum +
      9 * ((N - 1) * N * (2 * N - 1)) =
      30 * (m - 16) * N + 3 * (3 * m - 63) * (N * (N - 1)) := by
    have := congrArg (6 * ·) hexpand
    simp only [Nat.mul_add] at this
    have ha : 6 * (9 * ((List.range N).map (fun ix => ix * ix)).sum) =
        9 * (6 * ((List.range N).map (fun ix => ix * ix)).sum) := by rw [Nat.mul_left_comm]
    have hb : 6 * ((3 * m - 63) * ((List.range N).map (fun ix => ix)).sum) =
        3 * (3 * m - 63) * (2 * ((List.range N).map (fun ix => ix)).sum) := by
      calc 6 * ((3 * m - 63) * ((List.range N).map (fun ix => ix)).sum)
          = (3 * 2) * ((3 * m - 63) * ((List.range N).map (fun ix => ix)).sum) := rfl
        _ = 3 * (3 * m - 63) * (2 * ((List.range N).map (fun ix => ix)).sum) := by
          rw [Nat.mul_assoc 3 2, Nat.mul_left_comm 2 (3 * m - 63), ← Nat.mul_assoc]
    rw [ha, hb, hs1, hs2] at this
    have hc : 6 * (5 * (m - 16) * N) = 30 * (m - 16) * N := by
      rw [← Nat.mul_assoc, ← Nat.mul_assoc]
    rw [hc] at this
    exact this
  have hpoly := poly_step_ge m N hN (by omega) (by omega)
  have h6ge : 6 * ((List.range (K - 3)).map (fun ix => (3 * (ix + 4) - 7) * (m - 3 * (ix + 4) - 4))).sum ≥
      12 * (5 * m * m + 60 * m + 15) := by
    change 6 * ((List.range N).map (fun ix => (3 * (ix + 4) - 7) * (m - 3 * (ix + 4) - 4))).sum ≥ _
    omega
  dsimp only
  omega

/-- **Main asymptotic theorem for Conjecture 10.3(a)**:
For all `m ≥ 260`, `p(m) > 4 * q_od^{eu,(A)}(2m)`. -/
theorem p_gt_4_q_od_ge_260 (m : Nat) (hm : m ≥ 260) :
    (allPartitions m).length > 4 * (Q_od_eu_A_list (2 * m)).length := by
  have hbal := balance_eq m (by omega)
  have hdef := total_deficit_le m
  have hsurp : ((P_ge2_inc m).map surplus).sum ≥ 5 * m * m + 60 * m + 15 := by
    have h1 := sum_map_le_of_nodup_subset (triples_nodup m) (triples_subset_P_ge2 m (by omega)) surplus
    have h2 := sum_triples_surplus_ge m hm
    omega
  omega

end C10_3a
