-- trureturing-ref: 027b9c0f0a3d034a6e2cfb04f42b245a14203619
import Target
import D5.S3.Zeros.NegativeIndexFibonacciAmplitudeBound

open Polynomial
open D5.S3.Zeros.NegativeIndexTribonacciAttainmentRefutation (a)
open D5.S3.Zeros.NegativeIndexFibonacciAmplitudeBound
  (amplitude conjecture_6_6_upper_bound)

private theorem coefficient_agreement
    {k : ℕ} (hk : 3 ≤ k) {seq : ℤ → Polynomial ℤ}
    (hone : seq 1 = 1)
    (hzero : ∀ m : ℤ, -((k : ℤ) - 2) ≤ m → m ≤ 0 → seq m = 0)
    (hrec : ∀ m : ℤ, seq m = seq (m + (k : ℤ)) -
      ∑ j ∈ Finset.Ico 1 k, X ^ j * seq (m + (j : ℤ))) :
    ∀ m : ℕ, seq (1 - (m : ℤ)) = a k m := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm : m = 0
    · subst m
      rw [a, ite_eq_left rfl]
      simpa using hone
    by_cases hsmall : m < k
    · rw [a, ite_eq_right hm, ite_eq_left (Or.inr hsmall)]
      exact hzero _ (by omega) (by omega)
    have hstep : a k m = a k (m - k) -
        ∑ j ∈ Finset.range (k - 1), X ^ (k - (j + 1)) * a k (m - k + (j + 1)) := by
      rw [a, ite_eq_right hm, ite_eq_right (by omega : ¬(k = 0 ∨ m < k))]
      exact congrArg (fun p => a k (m - k) - p)
        (Fin.sum_univ_eq_sum_range
          (fun j => X ^ (k - (j + 1)) * a k (m - k + (j + 1))) (k - 1))
    have hsum : (∑ j ∈ Finset.Ico 1 k, X ^ j * seq (1 - (m : ℤ) + (j : ℤ))) =
        ∑ j ∈ Finset.range (k - 1), X ^ (k - (j + 1)) * a k (m - k + (j + 1)) := by
      rw [Finset.sum_Ico_eq_sum_range]
      calc
        _ = ∑ j ∈ Finset.range (k - 1),
            X ^ (k - ((k - 1 - 1 - j) + 1)) * a k (m - k + ((k - 1 - 1 - j) + 1)) := by
              apply Finset.sum_congr rfl
              intro j hj
              have hj' := Finset.mem_range.mp hj
              rw [show k - ((k - 1 - 1 - j) + 1) = 1 + j by omega,
                show m - k + ((k - 1 - 1 - j) + 1) = m - (1 + j) by omega,
                show 1 - (m : ℤ) + ((1 + j : ℕ) : ℤ) =
                  1 - ((m - (1 + j) : ℕ) : ℤ) by omega,
                ih (m - (1 + j)) (by omega)]
        _ = _ := Finset.sum_range_reflect
          (fun j => X ^ (k - (j + 1)) * a k (m - k + (j + 1))) (k - 1)
    calc
      seq (1 - (m : ℤ)) = seq (1 - (m : ℤ) + (k : ℤ)) -
          ∑ j ∈ Finset.Ico 1 k, X ^ j * seq (1 - (m : ℤ) + (j : ℤ)) := hrec _
      _ = a k m := by
        rw [hstep, hsum, show 1 - (m : ℤ) + (k : ℤ) = 1 - ((m - k : ℕ) : ℤ) by omega,
          ih (m - k) (by omega)]

theorem wishpool_solution : wishpool_target_prop := by
  intro k hk seq hone hzero hrec n hn hseq z hz hroot
  have heq : seq n = D5.S3.Zeros.NegativeIndexTribonacciAttainmentRefutation.F k n := by
    have hn' : 1 - (((1 - n).toNat : ℕ) : ℤ) = n := by omega
    simpa only [D5.S3.Zeros.NegativeIndexTribonacciAttainmentRefutation.F, hn'] using
      coefficient_agreement hk hone hzero hrec (1 - n).toNat
  let values : Set ℝ := (fun x : ℂ => ‖x‖ ^ k) ''
    {x : ℂ | x ≠ 0 ∧ ((seq n).map (Int.castRingHom ℂ)).eval x = 0}
  have hmap : (seq n).map (Int.castRingHom ℂ) ≠ 0 := by
    intro he
    apply hseq
    apply Polynomial.map_injective (Int.castRingHom ℂ) Int.cast_injective
    simpa using he
  have hfin : values.Finite :=
    ((Polynomial.finite_setOfPred_isRoot hmap).subset (fun _ h => h.2)).image _
  have hzmem : ‖z‖ ^ k ∈ values := ⟨z, ⟨hz, hroot⟩, rfl⟩
  have hbound := conjecture_6_6_upper_bound hk hn
  rw [← heq, amplitude, ite_eq_right hseq] at hbound
  exact (le_csSup hfin.bddAbove hzmem).trans hbound
