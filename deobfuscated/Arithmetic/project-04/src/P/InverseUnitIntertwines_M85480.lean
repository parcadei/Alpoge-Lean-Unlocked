import P.DefinableCoordinateBounds_M63038
import P.ExistsIterateStablePrimeSubset_M34353
import P.FinrankAdjoinLeCardOfGaloisLabels_M13486
import P.ExistsIntermediateFieldWithIndepGenera_M94872
import P.FinrankAdjoinLeCardOfGaloisLabels_M72826
set_option autoImplicit false

noncomputable section
namespace UniformPoints_1.IntermediateFieldPolynomialRing.S
open MvPolynomial IntermediateField Set Module GT
variable {k L : Type} [Field k] [Field L] [Algebra k L]
theorem hyp {n : ℕ} {w : Option (Fin n) → L} (tb : IsTranscendenceBasis k (w ∘ some)) :
    ∃ R : MvPolynomial (Fin (n + 1)) k, aeval (w ∘ finSuccEquiv n) R = 0 ∧ ∀ P, aeval (w ∘ finSuccEquiv n) P = 0 → R ∣ P := by
  have weighted_idempotent_presentation : (fun o : Option (Fin n) => o.elim (w none) (w ∘ some)) = w := funext (by rintro (_ | _) <;> rfl)
  have nonarchimedean_sum_le_one_mul : ¬ AlgebraicIndependent k w := fun i => (tb.1.option_iff_transcendental (w none)).1 (weighted_idempotent_presentation.symm ▸ i) (tb.isAlgebraic.1 _)
  obtain ⟨R, z, p⟩ := (RingHom.ker_isPrime (aeval (R := k) w)).exists_mem_prime_of_ne_bot (mt algebraicIndependent_iff_ker_eq_bot.2 nonarchimedean_sum_le_one_mul)
  have a := UniformPoints_1.PolynomialValuations_1.S.thi_100 (a := w none) tb.1 p (weighted_idempotent_presentation.symm ▸ z)
  rw [weighted_idempotent_presentation] at a
  refine ⟨rename (finSuccEquiv n).symm R, ?_, fun P u => ?_⟩
  · rw [aeval_rename, Function.comp_assoc, Equiv.self_comp_symm]; exact z
  · have := map_dvd (rename (finSuccEquiv n).symm) (a.1 (rename (finSuccEquiv n) P) (by rwa [aeval_rename]))
    rwa [rename_rename, Equiv.symm_comp_self, rename_id_apply] at this
theorem derivation_frame_base_change {n : ℕ} (D : Fin n → Derivation k L L) (j : ℕ) (g : L) : Regular_1 D j g ↔ g ∈ UniformBounds_1.ThetaAdditionLaw D j := by
  refine ⟨fun h => UniformBounds_1.mem_valuation_submodule_iff.2 fun O o => ?_, fun h O o o' => ?_⟩
  · obtain ⟨a, u, e⟩ := h O o.1 o.2
    refine ⟨fun i => u i, fun i => (u i).2, ?_⟩
    rw [one_mul, ← map_pow]
    exact (O.valuation_le_iff _ _).2 ⟨a, e.symm⟩
  · obtain ⟨u, hu, l⟩ := UniformBounds_1.mem_valuation_submodule_iff.1 h O ⟨o, o'⟩
    rw [one_mul, ← map_pow] at l
    obtain ⟨a, e⟩ := (O.valuation_le_iff _ _).1 l
    exact ⟨a, fun i => ⟨u i, hu i⟩, e.symm⟩
theorem inu_100 (uniform_algebra_bounds_of_dehomogenization : UniformBounds_1.ideal_extension_condition) : UniformPoints_1.S.fin_110 := by
  intro va norm_sq_mul_pow_le_sum_of_squares k L _ _ _ _ _ n v z D gt tb mollify_support_and_fderiv ev
  have exists_valuation_comparison_family : UniformBounds_1.OrthogonalTripotentDecomposition z D := ⟨gt.1, tb, fun a b => (congrFun (congrFun mollify_support_and_fderiv a) b).trans Matrix.one_apply⟩
  have sp : ∀ j, Submodule.span k {g | Regular_1 D j g} = UniformBounds_1.ThetaAdditionLaw D j := fun j => by
    rw [show {g | Regular_1 D j g} = (UniformBounds_1.ThetaAdditionLaw D j : Set L) from Set.ext (derivation_frame_base_change D j), Submodule.span_eq]
  have lv := uniform_algebra_bounds_of_dehomogenization k L gt.1 (Fin n) z D exists_valuation_comparison_family
  have : SetLike.GradedMonoid (UniformBounds_1.ThetaAdditionLaw D) :=
    { one_mem := (derivation_frame_base_change D 0 1).1 fun O _ _ => ⟨1, fun _ => 1, by rw [pow_zero, mul_one]; rfl⟩
      mul_mem := fun i j _ _ a b => (lv i).2.1 j (Submodule.mul_mem_mul a b) }
  obtain ⟨m, hm⟩ : ∃ m, m = 2 ^ 2 ^ (n + 12) := ⟨_, rfl⟩
  obtain ⟨g, symmetric_shear_conjugation, a, w, tez_100, twm_100, analytic_tensor_entry⟩ := UniformPoints_1.IntermediateFieldCoordinates_2.S.exists_intermediate_field_with_indep_generators gt.1 tb (va n k L z D gt.1 UniformBounds_1.IntegralFieldExtensions_3.exists_iterate_stable_prime_subset tb mollify_support_and_fderiv gt m hm.ge)
    fun _ O _ _ => ⟨1, fun _ => 1, by rw [Matrix.det_isEmpty, one_pow, mul_one]; rfl⟩
  simp only [sp] at analytic_tensor_entry
  obtain ⟨R, z, h⟩ := hyp tez_100
  have d := exists_exponential_counting_parameters hm (finrank_adjoin_le_card_of_galois_labels (hm ▸ Nat.two_pow_pos _) _ h (UniformBounds_1.ThetaAdditionLaw D) (fun j => (lv j).1) (ev.mono fun j u => by rwa [sp] at u) symmetric_shear_conjugation ((derivation_frame_base_change D m g).1 a) fun i => analytic_tensor_entry _)
  have f := norm_sq_mul_pow_le_sum_of_squares k L (n + 1) R.totalDegree _ (w ∘ finSuccEquiv n) ⟨{R}, fun A e => (congrArg _ e).le, rfl⟩ (gen z h)
    (by rwa [(finSuccEquiv n).surjective.range_comp])
  have l := (Nat.cast_le (α := ℕ∞)).2 (Nat.pow_le_pow_right two_pos d)
  exact ⟨f.1.trans l, fun W _ _ q => (f.2 W q).trans l⟩
end UniformPoints_1.IntermediateFieldPolynomialRing.S
