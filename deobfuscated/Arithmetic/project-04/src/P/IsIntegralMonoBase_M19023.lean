module
public import P.ExplicitInequalities_M28577

@[expose] public section

noncomputable section
namespace w_arith.log_derivative_unit_det_criterion
open AbcStatement_1 NumberField Height MvPolynomial Module w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.EffectiveHeightBounds w_arith.V.EffectiveHeightBounds.HeightTransfer_1
open w_arith.NumberFieldProjectiveHeights

theorem is_integral_mono_base {K : Type} [Field K] [CharZero K] {R R' : Subalgebra ℚ K} (hle : R ≤ R') {x : K}
    (hx : IsIntegral R x) : IsIntegral R' x := by
  let : Algebra R R' := (Subalgebra.inclusion hle : R →+* R').toAlgebra
  have : IsScalarTower R R' K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact hx.tower_top

theorem integral_deriv_of_mem_adjoin {K : Type} [Field K] [CharZero K] (R : Subalgebra ℚ K)
    (D : Derivation ℚ K K) (S : Set K) (hS : ∀ s ∈ S, IsIntegral R s ∧ IsIntegral R (D s)) :
    ∀ r ∈ Algebra.adjoin ℚ S, IsIntegral R r ∧ IsIntegral R (D r) := by
  intro r hr
  induction hr using Algebra.adjoin_induction with
  | mem x hx => exact hS x hx
  | algebraMap q =>
    refine ⟨?_, by rw [D.map_algebraMap]; exact isIntegral_zero⟩
    rw [IsScalarTower.algebraMap_apply ℚ R K]
    exact isIntegral_algebraMap
  | add x y _ _ hx hy => exact ⟨hx.1.add hy.1, by rw [map_add]; exact hx.2.add hy.2⟩
  | mul x y _ _ hx hy =>
    refine ⟨hx.1.mul hy.1, ?_⟩
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact (hx.1.mul hy.2).add (hy.1.mul hx.2)

theorem valuation_subalgebra_condition.finite_integral_derivation_bound {E : FinitelyIndexedField} {O : ValuationSubring E.K} {L : Set E.K} {g : ℕ} {ι : Type} {ξ : ι → E.K}
    {R : Subalgebra ℚ E.K} (h : valuation_subalgebra_condition E O L g ξ R) (S : Set E.K) (hS : S.Finite) (hO : ∀ s ∈ S, s ∈ O)
    (hD : ∀ D : Derivation ℚ E.K E.K, (∀ j, ∃ c : ℚ, D (ξ j) = c • ξ j) → ∀ s ∈ S,
      IsIntegral (R ⊔ Algebra.adjoin ℚ S : Subalgebra ℚ E.K) (D s)) :
    valuation_subalgebra_condition E O L g ξ (R ⊔ Algebra.adjoin ℚ S) := by
  obtain ⟨hfg, h_loc_7541, hL, has_deriv_at_radial_eval⟩ := h
  set R' : Subalgebra ℚ E.K := R ⊔ Algebra.adjoin ℚ S
  have hle : R ≤ R' := le_sup_left
  let A : Subalgebra ℚ E.K :=
    { O.toSubring with algebraMap_mem' := fun q => h_loc_7541 _ (R.algebraMap_mem q) }
  have hRA : R' ≤ A := sup_le (fun r hr => h_loc_7541 r hr) (Algebra.adjoin_le fun s hs => hO s hs)
  refine ⟨hfg.sup ?_, fun r hr => hRA hr, fun s hs hg h_loc_7349 => hle (hL s hs hg h_loc_7349), fun D h_ne_zero_305 => ⟨?_, ?_⟩⟩
  · simpa using Subalgebra.fg_adjoin_finset (R := ℚ) hS.toFinset
  · have hadj : R' = Algebra.adjoin ℚ ((R : Set E.K) ∪ S) := by
      rw [Algebra.adjoin_union, Algebra.adjoin_eq]
    intro r hr
    rw [hadj] at hr
    refine (integral_deriv_of_mem_adjoin R' D _ ?_ r hr).2
    rintro s (hs | hs)
    · exact ⟨isIntegral_algebraMap (x := (⟨s, hle hs⟩ : R')),
        is_integral_mono_base hle ((has_deriv_at_radial_eval D h_ne_zero_305).1 s hs)⟩
    · exact ⟨isIntegral_algebraMap (x := (⟨s, le_sup_right (a := R) (Algebra.subset_adjoin hs)⟩ : R')),
        hD D h_ne_zero_305 s hs⟩
  · exact fun s hs hg => is_integral_mono_base (K := E.K) hle ((has_deriv_at_radial_eval D h_ne_zero_305).2 s hs hg)

end w_arith.log_derivative_unit_det_criterion
