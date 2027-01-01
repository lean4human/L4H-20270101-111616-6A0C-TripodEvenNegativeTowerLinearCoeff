import Target
import Mathlib.RingTheory.PowerSeries.Basic


private lemma geom_coeff (s : ℤ) (e t : ℕ) :
    PowerSeries.coeff t (tripodGeometric s e) = if e ∣ t then s ^ (t / e) else 0 := by
  simp [tripodGeometric]

private lemma geom_coeff_zero (s : ℤ) (e : ℕ) :
    PowerSeries.coeff 0 (tripodGeometric s e) = 1 := by
  simp [tripodGeometric]

private lemma geom_coeff_lt (s : ℤ) {e t : ℕ} (ht : t < e) (h0 : t ≠ 0) :
    PowerSeries.coeff t (tripodGeometric s e) = 0 := by
  rw [geom_coeff, ite_eq_right]
  intro h
  exact h0 (Nat.eq_zero_of_dvd_of_lt h ht)

private lemma prod_geom_coeff_zero {ι : Type*} (s : ι → ℤ) (e : ι → ℕ) (t : Finset ι) :
    PowerSeries.coeff 0 (∏ j ∈ t, tripodGeometric (s j) (e j)) = 1 := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert x t hx ih =>
    rw [Finset.prod_insert hx, PowerSeries.coeff_mul]
    simp [geom_coeff_zero, ih]

private lemma prod_geom_coeff_one (s : ℕ → ℤ) (e : ℕ → ℕ) (t : Finset ℕ)
    (he : ∀ j ∈ t, 2 ≤ e j) :
    PowerSeries.coeff 1 (∏ j ∈ t, tripodGeometric (s j) (e j)) = 0 := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [PowerSeries.coeff_one]
  | insert x t hx ih =>
    rw [Finset.prod_insert hx, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    have hx2 : 2 ≤ e x := he x (Finset.mem_insert_self x t)
    have h1 : PowerSeries.coeff 1 (tripodGeometric (s x) (e x)) = 0 :=
      geom_coeff_lt _ (by omega) (by omega)
    have h0 : PowerSeries.coeff 0 (tripodGeometric (s x) (e x)) = 1 := geom_coeff_zero _ _
    have ih' : PowerSeries.coeff 1 (∏ j ∈ t, tripodGeometric (s j) (e j)) = 0 :=
      ih (fun j hj => he j (Finset.mem_insert_of_mem hj))
    have hz : PowerSeries.coeff 0 (∏ j ∈ t, tripodGeometric (s j) (e j)) = 1 :=
      prod_geom_coeff_zero _ _ _
    simp [h1, h0, ih', hz]

theorem wishpool_solution : wishpool_target_prop := by
  intro a b ha hb
  unfold tripodCoeff tripodTrunc
  simp only [map_add, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have hshift : ∀ (m n : ℕ) (f : PowerSeries ℤ), 1 ≤ m + n →
      PowerSeries.coeff 1 ((PowerSeries.X : PowerSeries ℤ) ^ (2 * m + 2 * n) * f) = 0 := by
    intro m n f h
    rw [PowerSeries.coeff_X_pow_mul', ite_eq_right (by omega)]
  have h10 : PowerSeries.coeff 1
      ((PowerSeries.X : PowerSeries ℤ) ^ (2 * 1 + 2 * 0) *
        (∏ j ∈ Finset.range 1, tripodGeometric a (2 * (j + 1))) *
        (∏ j ∈ Finset.range 0, tripodGeometric b (2 * (j + 1))) *
        (∏ j ∈ Finset.range (1 + 1), tripodGeometric (-1) (2 * (1 + 0 + j) + 1))) = 0 := by
    rw [mul_assoc, mul_assoc]; exact hshift 1 0 _ (by omega)
  have h01 : PowerSeries.coeff 1
      ((PowerSeries.X : PowerSeries ℤ) ^ (2 * 0 + 2 * 1) *
        (∏ j ∈ Finset.range 0, tripodGeometric a (2 * (j + 1))) *
        (∏ j ∈ Finset.range 1, tripodGeometric b (2 * (j + 1))) *
        (∏ j ∈ Finset.range (1 + 1), tripodGeometric (-1) (2 * (0 + 1 + j) + 1))) = 0 := by
    rw [mul_assoc, mul_assoc]; exact hshift 0 1 _ (by omega)
  have h11 : PowerSeries.coeff 1
      ((PowerSeries.X : PowerSeries ℤ) ^ (2 * 1 + 2 * 1) *
        (∏ j ∈ Finset.range 1, tripodGeometric a (2 * (j + 1))) *
        (∏ j ∈ Finset.range 1, tripodGeometric b (2 * (j + 1))) *
        (∏ j ∈ Finset.range (1 + 1), tripodGeometric (-1) (2 * (1 + 1 + j) + 1))) = 0 := by
    rw [mul_assoc, mul_assoc]; exact hshift 1 1 _ (by omega)
  rw [h10, h01, h11]
  simp only [Finset.prod_range_zero, mul_one, add_zero]
  rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have e1 : PowerSeries.coeff 1 (tripodGeometric (-1) (2 * 0 + 1) * tripodGeometric (-1) (2 * 1 + 1)) = -1 := by
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, geom_coeff]
    norm_num
  have x0 : PowerSeries.coeff 0 ((PowerSeries.X : PowerSeries ℤ) ^ (2 * 0 + 2 * 0)) = 1 := by simp
  have x1 : PowerSeries.coeff 1 ((PowerSeries.X : PowerSeries ℤ) ^ (2 * 0 + 2 * 0)) = 0 := by simp
  rw [e1, x0, x1]
  norm_num
