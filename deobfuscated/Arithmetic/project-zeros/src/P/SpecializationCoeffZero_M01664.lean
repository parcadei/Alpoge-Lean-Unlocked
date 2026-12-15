module
public import P.AuxiliaryHypothesis_M27540
public import P.ExistsBoundedReductionOfLocalBounds_M68072
public import P.TendstoOfFlatValuationTransfer_M80329
public import P.IsAlgebraicOfPolynomialRelation_M18057
public import P.ExistsRootReflectionMatrix_M22305
public import P.ExistsIntegralCommutatorExpansion_M72738
public import P.PolynomialExpressionBoundMapOfMonomial_M92575
public import P.RecursiveWeightBoundZero_M39982
public import P.ExistsUniformValuationBoundOfIsAlgebra_M30984
public import P.ContDiffAtSmulFderivApply_M61821
public import P.SquareCornerBounds_M94311

@[expose] public section

open Filter
noncomputable section
namespace ExtendedRiemannHypothesis_1.PrimeReduction_3.ExactFibreBounds
open Ari_102 Ari_102.Pri_101 Ari_102.PrimeLocalAnalysis ExtendedRiemannHypothesis_1.PrimeReduction_3
namespace auxiliary_hypothesis

section Witt
variable {A : Type} [CommRing A]

private def augment_column (A : Type) [CommRing A] : ideal_measure_space A →ₐ[ℤ] A := MonoidAlgebra.lift ℤ A A (MonoidHom.id A)

private theorem augment_column_expansion (t : A) : augment_column A (exists_integral_commutator_expansion t) = t := by simp [augment_column, exists_integral_commutator_expansion]

private theorem ideal_character_ext {B : Type} [AddCommGroup B] (f g : ideal_measure_space A →+ B) (h : ∀ t, f (exists_integral_commutator_expansion t) = g (exists_integral_commutator_expansion t))
    (χ : ideal_measure_space A) : f χ = g χ := by
  induction χ using MonoidAlgebra.induction_on with
  | of t => exact h t
  | add _ _ hx hy => rw [map_add, map_add, hx, hy]
  | smul z _ hx => rw [map_zsmul, map_zsmul, hx]

private def additive_quotient_map (A : Type) [CommRing A] : A →+ ideal_measure_space A ⧸ eval_eq_zero_of_mapped_theta_vanishing A :=
  AddMonoidHom.mk' (fun t => Ideal.Quotient.mk _ (exists_integral_commutator_expansion t)) fun s t => by
    rw [← map_add, eq_comm, Ideal.Quotient.eq]
    exact mul_vec_mem_residue s t

private theorem mem_annihilator_of_augment_eq_zero {χ : ideal_measure_space A} (h : augment_column A χ = 0) : χ ∈ eval_eq_zero_of_mapped_theta_vanishing A := by
  have key : Ideal.Quotient.mk (eval_eq_zero_of_mapped_theta_vanishing A) χ = additive_quotient_map A (augment_column A χ) :=
    ideal_character_ext (Ideal.Quotient.mk (eval_eq_zero_of_mapped_theta_vanishing A) : ideal_measure_space A →+ ideal_measure_space A ⧸ eval_eq_zero_of_mapped_theta_vanishing A)
      ((additive_quotient_map A).comp (augment_column A : ideal_measure_space A →+ A)) (fun t => by
        change Ideal.Quotient.mk (eval_eq_zero_of_mapped_theta_vanishing A) (exists_integral_commutator_expansion t) = additive_quotient_map A (augment_column A (exists_integral_commutator_expansion t))
        rw [augment_column_expansion]
        rfl) χ
  rw [← Ideal.Quotient.eq_zero_iff_mem, key, h, map_zero]

variable (p : ℕ) [Fact p.Prime] [CharP A p] [PerfectRing A p]

omit [Fact p.Prime] [PerfectRing A p] in
private theorem prime_mem_annihilator_locus : (p : ideal_measure_space A) ∈ eval_eq_zero_of_mapped_theta_vanishing A :=
  mem_annihilator_of_augment_eq_zero (by rw [map_natCast, CharP.cast_eq_zero])

private theorem ideal_le_square_sup_span : eval_eq_zero_of_mapped_theta_vanishing A ≤ eval_eq_zero_of_mapped_theta_vanishing A * eval_eq_zero_of_mapped_theta_vanishing A ⊔ Ideal.span {(p : ideal_measure_space A)} := by
  have hp : p.Prime := Fact.out
  refine Ideal.span_le.2 ?_
  rintro _ ⟨s, t, rfl⟩
  obtain ⟨a, rfl⟩ := surjective_frobenius A p s
  obtain ⟨b, rfl⟩ := surjective_frobenius A p t
  obtain ⟨u, hu⟩ := exists_add_pow_prime_eq hp (exists_integral_commutator_expansion a) (exists_integral_commutator_expansion b)
  obtain ⟨v, wed_100⟩ := exists_add_pow_prime_eq hp (mul_vec_mem_ideal a b) (exists_integral_commutator_expansion (a + b))
  have hsum : mul_vec_mem_ideal a b + exists_integral_commutator_expansion (a + b) = exists_integral_commutator_expansion a + exists_integral_commutator_expansion b := by rw [mul_vec_mem_ideal, sub_add_cancel]
  have key : mul_vec_mem_ideal (frobenius A p a) (frobenius A p b) =
      mul_vec_mem_ideal a b ^ p + p * (mul_vec_mem_ideal a b * exists_integral_commutator_expansion (a + b) * v - exists_integral_commutator_expansion a * exists_integral_commutator_expansion b * u) := by
    rw [mul_vec_mem_ideal, ← map_add]
    simp only [frobenius_def, integral_expansion_pow]
    rw [hsum] at wed_100
    linear_combination wed_100 - hu
  rw [key]
  refine Submodule.add_mem_sup ?_ (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _))
  rw [← sq]
  exact Ideal.pow_le_pow_right hp.two_le (Ideal.pow_mem_pow (mul_vec_mem_residue a b) p)

private theorem ideal_le_pow_sup_span (n : ℕ) : eval_eq_zero_of_mapped_theta_vanishing A ≤ eval_eq_zero_of_mapped_theta_vanishing A ^ n ⊔ Ideal.span {(p : ideal_measure_space A)} := by
  induction n with
  | zero => simp
  | succ n ih =>
    refine (ideal_le_square_sup_span p).trans (sup_le ((Ideal.mul_mono_left ih).trans ?_) le_sup_right)
    rw [Ideal.sup_mul, pow_succ]
    exact sup_le_sup_left Ideal.mul_le_left _

omit [CharP A p] [PerfectRing A p] in
private theorem specialization_coeff_zero (χ : ideal_measure_space A) : (exists_aeval_compatible_specialization p A χ).coeff 0 = augment_column A χ :=
  ideal_character_ext ((WittVector.constantCoeff : WittVector p A →+* A).toAddMonoidHom.comp
    (exists_aeval_compatible_specialization p A : ideal_measure_space A →+ WittVector p A)) (augment_column A : ideal_measure_space A →+ A) (fun t => by
      change (exists_aeval_compatible_specialization p A (exists_integral_commutator_expansion t)).coeff 0 = augment_column A (exists_integral_commutator_expansion t)
      rw [commutator_expansion_eq_teichmuller, augment_column_expansion, WittVector.teichmuller_coeff_zero]) χ

private theorem prime_pow_dvd_witt_specialization {n : ℕ} {χ : ideal_measure_space A} (h : χ ∈ eval_eq_zero_of_mapped_theta_vanishing A ^ n) :
    (p : WittVector p A) ^ n ∣ exists_aeval_compatible_specialization p A χ := by
  have h₁ : (eval_eq_zero_of_mapped_theta_vanishing A).map (exists_aeval_compatible_specialization p A) ≤ Ideal.span {(p : WittVector p A)} := by
    rw [Ideal.map_le_iff_le_comap]
    refine Ideal.span_le.2 ?_
    rintro _ ⟨s, t, rfl⟩
    rw [SetLike.mem_coe, Ideal.mem_comap, WittVector.mem_span_p_iff_coeff_zero_eq_zero, specialization_coeff_zero]
    simp [mul_vec_mem_ideal, augment_column_expansion]
  rw [← Ideal.mem_span_singleton, ← Ideal.span_singleton_pow]
  refine Ideal.pow_right_mono h₁ n ?_
  rw [← Ideal.map_pow]
  exact Ideal.mem_map_of_mem _ h

theorem mem_ideal_pow_of_dvd {n : ℕ} {χ : ideal_measure_space A} (h : (p : WittVector p A) ^ n ∣ exists_aeval_compatible_specialization p A χ) :
    χ ∈ eval_eq_zero_of_mapped_theta_vanishing A ^ n := by
  induction n generalizing χ with
  | zero => simp
  | succ n ih =>
    have hχ : χ ∈ eval_eq_zero_of_mapped_theta_vanishing A := by
      refine mem_annihilator_of_augment_eq_zero ?_
      rw [← specialization_coeff_zero p, ← WittVector.mem_span_p_iff_coeff_zero_eq_zero, Ideal.mem_span_singleton]
      exact (dvd_pow_self _ n.succ_ne_zero).trans h
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (ideal_le_pow_sup_span p (n + 1) hχ)
    obtain ⟨ψ, rfl⟩ := Ideal.mem_span_singleton'.1 hb
    rw [map_add, dvd_add_right (prime_pow_dvd_witt_specialization p ha), map_mul, map_natCast] at h
    obtain ⟨w, hw⟩ := h
    have hψ : exists_aeval_compatible_specialization p A ψ = (p : WittVector p A) ^ n * w := by
      refine sub_eq_zero.1 (WittVector.eq_zero_of_p_mul_eq_zero _ ?_)
      linear_combination hw
    refine add_mem ha ?_
    rw [pow_succ]
    exact Ideal.mul_mem_mul (ih ⟨w, hψ⟩) (prime_mem_annihilator_locus p)

end Witt

end auxiliary_hypothesis
end ExtendedRiemannHypothesis_1.PrimeReduction_3.ExactFibreBounds
