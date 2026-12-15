import SmoothMomentProof.BlockReduction

open Finset Filter
open scoped Topology BigOperators

def SmoothMoment.primeBand (k : ℕ) : Finset ℕ :=
  (Ioc k (k^2)).filter Nat.Prime

def SmoothMoment.multiples (N p : ℕ) (hp : 0 < p) : Finset ℕ :=
  (Icc 1 (N/p)).map ⟨fun j => p*j, fun _ _ h => Nat.eq_of_mul_eq_mul_left hp h⟩

theorem SmoothMoment.mem_multiples {N p m : ℕ} (hp : 0 < p) :
    m ∈ multiples N p hp ↔ 1 ≤ m ∧ m ≤ N ∧ p ∣ m := by
  constructor
  · intro hm
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hm
    simp only [Finset.mem_Icc] at hj
    refine ⟨Nat.mul_pos hp hj.1, ?_, dvd_mul_right p j⟩
    change p * j ≤ N
    simpa [Nat.mul_comm p j] using (Nat.le_div_iff_mul_le hp).mp hj.2
  · rintro ⟨hm, hN, j, rfl⟩
    exact Finset.mem_map.mpr ⟨j, Finset.mem_Icc.mpr ⟨by nlinarith,
      (Nat.le_div_iff_mul_le hp).mpr (by simpa [Nat.mul_comm] using hN)⟩, rfl⟩

theorem SmoothMoment.large_primes_unique {n p q k : ℕ}
    (hn : 0 < n) (hN : n ≤ k^2)
    (hp : p.Prime) (hq : q.Prime) (hpk : k < p) (hqk : k < q)
    (hpn : p ∣ n) (hqn : q ∣ n) : p = q := by
  by_contra hne
  have hc : p.Coprime q := (Nat.coprime_primes hp hq).2 hne
  have hpnq : p*q ∣ n := hc.mul_dvd_of_dvd_of_dvd hpn hqn
  have hle := Nat.le_of_dvd hn hpnq
  have hlt : k*k < p*q := Nat.mul_lt_mul_of_lt_of_le hpk hqk.le hq.pos
  nlinarith

theorem SmoothMoment.count_partition (k : ℕ) (hk : 1 ≤ k) :
    count (k^2) k + (∑ p ∈ primeBand k, ((k^2 / p : ℕ) : ℝ)) = (k : ℝ)^2 := by
  let fibers (p : ℕ) := if h : 0 < p then multiples (k^2) p h else ∅
  have hf {p : ℕ} (hp : p ∈ primeBand k) : p.Prime ∧ k < p ∧ p ≤ k^2 := by
    simpa [primeBand, and_assoc, and_left_comm, and_comm] using hp
  have hdisj : ((primeBand k : Finset ℕ) : Set ℕ).PairwiseDisjoint fibers := by
    intro p hp q hq hpq
    have hp' : p ∈ primeBand k := hp
    have hq' : q ∈ primeBand k := hq
    change Disjoint (fibers p) (fibers q)
    rw [Finset.disjoint_left]
    intro n hn hm
    rw [show fibers p = multiples (k^2) p (hf hp').1.pos by simp [fibers, (hf hp').1.pos],
      mem_multiples] at hn
    rw [show fibers q = multiples (k^2) q (hf hq').1.pos by simp [fibers, (hf hq').1.pos],
      mem_multiples] at hm
    exact hpq (large_primes_unique (by omega) hn.2.1 (hf hp').1 (hf hq').1 (hf hp').2.1
      (hf hq').2.1 hn.2.2 hm.2.2)
  have hbad : ((Icc 1 (k^2)).filter (fun n => ¬ n.maxPrimeFac ≤ k)) =
      (primeBand k).biUnion fibers := by
    ext n
    rw [Finset.mem_filter, Finset.mem_Icc, Finset.mem_biUnion]
    constructor
    · rintro ⟨⟨hn, hN⟩, hlarge⟩
      have hn' : 1 < n := by
        by_contra hn'
        have he : n = 1 := by omega
        simp [he, hk] at hlarge
      have hpos := Nat.prime_maxPrimeFac_of_one_lt hn'
      refine ⟨n.maxPrimeFac, ?_, ?_⟩
      · simp only [primeBand, Finset.mem_filter, Finset.mem_Ioc]
        exact ⟨⟨by omega, Nat.maxPrimeFac_le.trans hN⟩, hpos⟩
      · rw [show fibers n.maxPrimeFac = multiples (k^2) n.maxPrimeFac hpos.pos by simp [fibers, hpos.pos],
          mem_multiples]
        exact ⟨hn, hN, Nat.maxPrimeFac_dvd⟩
    · rintro ⟨p, hp, hn⟩
      rw [show fibers p = multiples (k^2) p (hf hp).1.pos by simp [fibers, (hf hp).1.pos],
        mem_multiples] at hn
      refine ⟨⟨hn.1, hn.2.1⟩, ?_⟩
      exact not_le_of_gt ((hf hp).2.1.trans_le (Nat.le_maxPrimeFac (by omega) (hf hp).1 hn.2.2))
  have hcount := Finset.card_filter_add_card_filter_not (s := Icc 1 (k^2))
      (fun n : ℕ => n.maxPrimeFac ≤ k)
  rw [hbad, Finset.card_biUnion hdisj] at hcount
  have hc : ∀ p ∈ primeBand k, (fibers p).card = k^2 / p := by
    intro p hp
    simp [fibers, (hf hp).1.pos, multiples, Nat.card_Icc]
  rw [Finset.sum_congr rfl hc] at hcount
  simp only [Nat.card_Icc, Nat.add_sub_cancel] at hcount
  simpa only [count, Nat.cast_add, Nat.cast_sum, Nat.cast_pow] using
    congrArg (fun n : ℕ => (n : ℝ)) hcount
