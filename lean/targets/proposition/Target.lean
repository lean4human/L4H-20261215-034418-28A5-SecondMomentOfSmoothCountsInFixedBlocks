import Mathlib

def wishpool_target_prop : Prop := (
by
  classical
  exact
    ∀ (r : ℕ) (α c : ℝ), 0 < r → 1 ≤ α →
      let cutoff : ℕ → ℝ := fun k => (k : ℝ) ^ α
      let indices : ℕ → Finset ℕ := fun k => Finset.Icc 1 (Nat.floor (cutoff k))
      Filter.Tendsto
        (fun k : ℕ =>
          (((indices k).filter (fun m => m.maxPrimeFac ≤ k)).card : ℝ) / cutoff k)
        Filter.atTop (nhds c) →
      let blockCount : ℕ → ℕ → ℕ := fun n k =>
        ((Finset.Icc 1 r).filter (fun i => (n + i).maxPrimeFac ≤ k)).card
      Filter.Tendsto
        (fun k : ℕ =>
          Finset.sum (indices k) (fun n => (blockCount n k : ℝ) ^ (2 : ℕ)) /
            ((r : ℝ) ^ (2 : ℕ) * cutoff k))
        Filter.atTop (nhds (c ^ (2 : ℕ)))
)
