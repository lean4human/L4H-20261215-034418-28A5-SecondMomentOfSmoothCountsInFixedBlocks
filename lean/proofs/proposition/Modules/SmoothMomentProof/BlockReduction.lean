import Mathlib

open Filter
open scoped Topology BigOperators

def SmoothMoment.indicator (k n : ℕ) : ℝ := if n.maxPrimeFac ≤ k then 1 else 0

theorem SmoothMoment.indicator_bounds (k n : ℕ) : 0 ≤ indicator k n ∧ indicator k n ≤ 1 := by
  unfold indicator
  split <;> norm_num

def SmoothMoment.count (N k : ℕ) : ℝ :=
  ((Finset.Icc 1 N).filter (fun n => n.maxPrimeFac ≤ k)).card

theorem SmoothMoment.count_eq_sum (N k : ℕ) :
    count N k = ∑ n ∈ Finset.Icc 1 N, indicator k n := by
  exact (Finset.sum_boole (fun n : ℕ => n.maxPrimeFac ≤ k) _).symm

theorem SmoothMoment.shift_error (k N : ℕ) (hN : 1 ≤ N) :
    (∑ n ∈ Finset.Icc 1 N, indicator k (n+1)) =
      count N k + (indicator k (N+1) - indicator k 1) := by
  have h₁ : Finset.Icc 1 N = Finset.Ico 1 (N+1) := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  have hs : (∑ n ∈ Finset.Ico 1 (N+1), indicator k (n+1)) =
      ∑ n ∈ Finset.Ico 2 (N+2), indicator k n := by
    simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using
      (Finset.sum_Ico_add (indicator k) 1 (N+1) 1)
  rw [count_eq_sum, h₁, hs]
  have hb := Finset.sum_eq_sum_Ico_succ_bot (a := 1) (b := N+1) (by omega) (indicator k)
  have ht := Finset.sum_Ico_succ_top (a := 2) (b := N+1) (by omega) (indicator k)
  change (∑ n ∈ Finset.Ico 2 (N+2), indicator k n) =
    (∑ n ∈ Finset.Ico 1 (N+1), indicator k n) + (indicator k (N+1) - indicator k 1)
  rw [ht, hb]
  ring

theorem SmoothMoment.block_one_sq (k n : ℕ) :
    (((Finset.Icc 1 1).filter (fun i => (n+i).maxPrimeFac ≤ k)).card : ℝ) ^ (2 : ℕ) =
      indicator k (n+1) := by
  unfold indicator
  rw [Finset.Icc_self, Finset.filter_singleton]
  by_cases h : (n + 1).maxPrimeFac ≤ k
  · rw [ite_eq_left h, ite_eq_left h]
    simp
  · rw [ite_eq_right h, ite_eq_right h]
    simp
