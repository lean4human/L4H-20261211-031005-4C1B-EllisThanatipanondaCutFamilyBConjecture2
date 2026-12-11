import Mathlib

def wishpool_target_prop : Prop :=
  let G : Set ℕ → ℕ → ℕ := fun C n =>
    Nat.strongRecOn (motive := fun _ => ℕ) n fun size previous =>
      sInf ({g : ℕ | ∃ d ∈ C, ∃ piles : Fin (d + 1) → ℕ,
        (∀ i, 1 ≤ piles i) ∧
        (Finset.univ : Finset (Fin (d + 1))).sum piles = size ∧
        g = (List.ofFn fun i =>
          if smaller : piles i < size then previous (piles i) smaller else 0).foldr Nat.xor 0}ᶜ)
  ∀ X Y : Set ℕ,
    X.Nonempty → Y.Nonempty →
    (∀ d ∈ X, Even d ∧ 4 ≤ d) →
    (∀ d ∈ Y, Odd d ∧ 5 ≤ d) →
    let x := sInf X
    let y := sInf Y
    3 * x < y →
    ∀ n : ℕ, 1 ≤ n → G (({1} : Set ℕ) ∪ X ∪ Y) n = G ({1, x} : Set ℕ) n
