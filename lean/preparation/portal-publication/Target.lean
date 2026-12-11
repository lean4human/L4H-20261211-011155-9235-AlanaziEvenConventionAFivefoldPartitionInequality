import Mathlib

def wishpool_target_prop : Prop :=
  ∀ n : ℕ, Even n → 2 ≤ n →
    let evenBelow := Nat.card {p : Nat.Partition n //
      (1 ∉ p.parts) ∧
      (p.parts.filter (fun a => a % 2 = 1)).Nodup ∧
      (∀ a ∈ p.parts, ∀ b ∈ p.parts, a % 2 = 0 → b % 2 = 1 → a < b)}
    let oddBelow := Nat.card {p : Nat.Partition n //
      (1 ∉ p.parts) ∧
      (p.parts.filter (fun a => a % 2 = 1)).Nodup ∧
      (∃ a ∈ p.parts, a % 2 = 1) ∧
      (∀ a ∈ p.parts, ∀ b ∈ p.parts, a % 2 = 1 → b % 2 = 0 → a < b)}
    5 * oddBelow < evenBelow
