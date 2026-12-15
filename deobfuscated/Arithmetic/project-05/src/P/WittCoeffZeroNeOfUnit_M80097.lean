module
public import P.AuxiliaryCondition_M10469

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w_arith.exists_symplectic_action_with_shift.Loc
open Polynomial Ari_102 Ari_102.Pri_101.PolynomialElimination_2 w_arith.exists_symplectic_action_with_shift.Core

theorem normalized_residue_map_reindex {γ ι ι' S : Type} [CommRing S] (c : γ → ℤ) (x : ι' → S) (e : ι → ι') :
    (normalized_residue_map c x).comp (MvPolynomial.rename (R := ℤ) (Sum.map (id : γ → γ) e)).toRingHom = normalized_residue_map c (x ∘ e) := by
  refine RingHom.ext fun P => ?_
  show MvPolynomial.eval₂ _ _ (MvPolynomial.rename _ P) = MvPolynomial.eval₂ _ _ P
  rw [MvPolynomial.eval₂_rename, Sum.elim_comp_map]
  rfl

theorem witt_coeff_zero_ne_of_unit {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] [Nontrivial S]
    {w : WittVector p S} (hw : IsUnit w) : w.coeff 0 ≠ 0 :=
  (hw.map (WittVector.constantCoeff (p := p) (R := S))).ne_zero

theorem is_unit_constant_coeff {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] {w : WittVector p S} (hw : IsUnit w) :
    IsUnit (w.coeff 0) :=
  hw.map (WittVector.constantCoeff (p := p) (R := S))

theorem normalized_residue_map_right {γ ι S : Type} [CommRing S] (c : γ → ℤ) (x : ι → S) (v : ι) :
    normalized_residue_map c x (MvPolynomial.X (Sum.inr v)) = x v := by
  show MvPolynomial.eval₂ _ _ (MvPolynomial.X _) = _
  rw [MvPolynomial.eval₂_X]
  rfl

theorem polynomial_auxiliary_criterion : reduction_hypothesis_2 := by
  intro h_arg_4993 h_arg_13615 δ n
  obtain ⟨isa_101, h_loc_24499⟩ := h_arg_4993 δ n
  refine ⟨isa_101, ?_⟩
  intro γ σ ν η ζ φ _ _ 𝒜 infinite_place_bounds_1 k M N f D' b c p _ Ω _ _ _ x r Q₀ R hn hW h_le_8158 h_loc_16015 h_arg_13934 hR1 h_le_389 complex_function_pairing hD' hr
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap (PrimeLocalAnalysis.padic_matrix_set_transform p) Ω).injective p
  set up := (MvPolynomial.rename (R := ℤ) (Sum.map (id : γ → γ) (padic_complex_valuation_partial_deriv (σ := σ) (ν := ν) (ζ := ζ) (φ := φ) (δ := δ)))).toRingHom
  set x' : σ ⊕ ν → WittVector p Ω := x ∘ padic_complex_valuation_partial_deriv
  have hcomp : (normalized_residue_map c x).comp up = normalized_residue_map c x' := normalized_residue_map_reindex c x padic_complex_valuation_partial_deriv
  have exists_mvpolynomial_of_bivariate : ∀ (P : (MvPolynomial (γ ⊕ (σ ⊕ ν)) ℤ)[X]) (t : WittVector p Ω),
      (P.map up).eval₂ (normalized_residue_map c x) t = residue_weighted_subobject c x' t P := by
    intro P t
    rw [eval₂_map, hcomp]
    rfl
  have h_loc_18551 : (period_polynomial_bounds 𝒜 δ f).W = 𝒜.W.map up := rfl
  have h_loc_12574 : ∀ i, (period_polynomial_bounds 𝒜 δ f).prime_ideal_matrix_lift i = (𝒜.prime_ideal_matrix_lift (f.getD 𝒜.inf) i).map up := fun _ => rfl
  have h_loc_1433 : ∀ i, (period_polynomial_bounds 𝒜 δ f).exists_rational_intertwiner_of_weight_vanishing i = (𝒜.exists_rational_intertwiner_of_weight_vanishing (f.getD 𝒜.inf) i).map up := fun _ => rfl
  have h_loc_13510 : ∀ i, (period_polynomial_bounds 𝒜 δ f).adjoint_conjugate_bracket_coordinates i = (𝒜.adjoint_conjugate_bracket_coordinates (f.getD 𝒜.inf) i).map up := fun _ => rfl
  have h_loc_2486 : ∀ j, (period_polynomial_bounds 𝒜 δ f).y j = (𝒜.y (f.getD 𝒜.inf) j).map up := fun _ => rfl
  have h_loc_16255 : (period_polynomial_bounds 𝒜 δ f).be = (𝒜.be (f.getD 𝒜.inf)).map up := rfl
  have hne_103 : normalized_residue_map c x (period_polynomial_bounds 𝒜 δ f).D = normalized_residue_map c x' 𝒜.D := by
    rw [← hcomp]
    rfl
  have h_loc_16566 : normalized_residue_map c x (period_polynomial_bounds 𝒜 δ f).β = x (slice_intersection_dimension_bound f (.inr (.inr 1))) := normalized_residue_map_right c x _
  have hunit : IsUnit (normalized_residue_map c x D') := WittVector.isUnit_of_coeff_zero_ne_zero _ hD'
  obtain ⟨h_loc_14607, h_arg_12771, h_arg_13568, h_arg_11015⟩ := (h_loc_16015 (WittVector p Ω) (normalized_residue_map c x)).1 hunit
  have h_loc_23688 : IsUnit (normalized_residue_map c x' 𝒜.D) := hne_103 ▸ h_loc_14607
  have roots : ∀ P : (WittVector p Ω)[X], P.Monic → P.Separable →
      ∃ Θ : Fin P.natDegree → WittVector p Ω, P = ∏ i, (X - C (Θ i)) ∧ Function.Injective Θ := by
    intro P hP hs
    obtain ⟨Θ, h, hinj⟩ := h_arg_13615 p Ω P hP hs.map
    exact ⟨Θ, h, fun i j hij => hinj (congrArg (fun w : WittVector p Ω => w.coeff 0) hij)⟩
  have h_monic_35 : ((period_polynomial_bounds 𝒜 δ f).W.map (normalized_residue_map c x)).Monic := by
    rw [h_loc_18551]
    exact (𝒜.monic.1.map up).map _
  have h_monic_14 : ∀ i, (((period_polynomial_bounds 𝒜 δ f).prime_ideal_matrix_lift i).map (normalized_residue_map c x)).Monic := by
    intro i
    rw [h_loc_12574]
    exact ((𝒜.monic.2 _ i).map up).map _
  obtain ⟨Θ, hΘ, h_loc_12274⟩ := roots _ h_monic_35 h_arg_13568
  choose ρ hρ h_integrable_55 using fun i => roots _ (h_monic_14 i) (h_arg_11015 i)
  have h_loc_21782 : ((period_polynomial_bounds 𝒜 δ f).W.map (normalized_residue_map c x)).natDegree = 𝒜.W.natDegree := by
    rw [h_loc_18551, (𝒜.monic.1.map up).natDegree_map, 𝒜.monic.1.natDegree_map]
  have h_loc_5693 : ∀ i, (((period_polynomial_bounds 𝒜 δ f).prime_ideal_matrix_lift i).map (normalized_residue_map c x)).natDegree = (𝒜.prime_ideal_matrix_lift (f.getD 𝒜.inf) i).natDegree := by
    intro i
    rw [h_loc_12574, ((𝒜.monic.2 _ i).map up).natDegree_map, (𝒜.monic.2 _ i).natDegree_map]
  have : Nonempty (Fin ((period_polynomial_bounds 𝒜 δ f).W.map (normalized_residue_map c x)).natDegree) := ⟨⟨0, by rw [h_loc_21782]; exact hW⟩⟩
  have h_loc_4153 : ∀ a, residue_weighted_subobject c x' (Θ a) 𝒜.W = 0 := by
    intro a
    have h0 : ((period_polynomial_bounds 𝒜 δ f).W.map (normalized_residue_map c x)).eval (Θ a) = 0 := by
      rw [hΘ, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ a) (by simp)
    rw [eval_map, h_loc_18551, exists_mvpolynomial_of_bivariate] at h0
    exact h0
  have hs : ∀ i a, ∃ s, ((period_polynomial_bounds 𝒜 δ f).exists_rational_intertwiner_of_weight_vanishing i).eval₂ (normalized_residue_map c x) (Θ a) = ρ i s := by
    intro i a
    have h0 : (((period_polynomial_bounds 𝒜 δ f).prime_ideal_matrix_lift i).map (normalized_residue_map c x)).eval (((period_polynomial_bounds 𝒜 δ f).exists_rational_intertwiner_of_weight_vanishing i).eval₂ (normalized_residue_map c x) (Θ a)) = 0 := by
      rw [eval_map, h_loc_12574, h_loc_1433, exists_mvpolynomial_of_bivariate, exists_mvpolynomial_of_bivariate]
      exact (h_arg_13934 (WittVector p Ω) x' (Θ a) h_loc_23688 (h_loc_4153 a)).2 _ i
    rw [hρ i, eval_prod, Finset.prod_eq_zero_iff] at h0
    obtain ⟨s, -, hs⟩ := h0
    exact ⟨s, by simpa [sub_eq_zero] using hs⟩
  choose s hs using hs
  let S : (period_polynomial_bounds 𝒜 δ f).WeightFiltrationSplitting (normalized_residue_map c x) (Fin ((period_polynomial_bounds 𝒜 δ f).W.map (normalized_residue_map c x)).natDegree)
      (fun i => Fin (((period_polynomial_bounds 𝒜 δ f).prime_ideal_matrix_lift i).map (normalized_residue_map c x)).natDegree) :=
    { Θ := Θ, ρ := ρ, s := s, inj := ⟨h_loc_12274, h_integrable_55⟩, weighted_monomial_mem := ⟨hΘ, hρ⟩, exists_rational_intertwiner_of_weight_vanishing := hs }
  obtain ⟨T, r', h_loc_8030, h_loc_2816, hr', hrange⟩ := ((h_loc_16015 (WittVector p Ω) (normalized_residue_map c x)).2 _ _ S).2 hunit
  obtain ⟨hTs, h_arg_11307, h_loc_22088, h_loc_6865, h_le_4924⟩ := h_loc_8030
  have h_loc_5812 : r' = r := funext fun a => (hunit.pow N).mul_left_cancel ((hr' a).trans (hr a).symm)
  have h_loc_17562 : T.filtered_piece_le_homogeneous_image ⊆ Set.range r := by
    rw [← h_loc_5812, hrange]
  have h_ne_zero_997 : T.vp.coeff 0 ≠ 0 := by
    rw [h_arg_11307]
    exact witt_coeff_zero_ne_of_unit h_arg_12771
  have hcard : ∀ i, Fintype.card (Fin (((period_polynomial_bounds 𝒜 δ f).prime_ideal_matrix_lift i).map (normalized_residue_map c x)).natDegree) ≤ δ := by
    intro i
    rw [Fintype.card_fin, h_loc_5693]
    exact h_le_8158 i
  have h_loc_3471 : ∀ a, ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ (fun l => x (.inl l)) Q₀ = (T.be a).coeff 0 ^ p ^ (n - 1) *
      ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ (Sum.elim (fun j => WittVector.teichmuller p ((T.y j a).coeff 0))
        fun i => T.z i (T.s i a)) R := by
    intro a
    refine complex_function_pairing Ω x' (Θ a) (fun j => (T.y j a).coeff 0) (fun i => T.z i (T.s i a)) ((T.be a).coeff 0)
      (is_unit_constant_coeff h_loc_23688) (fun j _ => by rw [h_loc_4153 a]) ?_ ?_ ?_
    · intro j
      have h := (h_le_4924 a).2.2 j
      rw [hne_103, h_loc_2486, exists_mvpolynomial_of_bivariate] at h
      rw [← WittVector.mul_coeff_zero]
      exact congrArg (fun w : WittVector p Ω => w.coeff 0) h
    · intro i
      have e : normalized_residue_map c x' 𝒜.D * T.z i (T.s i a) =
          residue_weighted_subobject c x' (residue_weighted_subobject c x' (Θ a) (𝒜.exists_rational_intertwiner_of_weight_vanishing (f.getD 𝒜.inf) i)) (𝒜.adjoint_conjugate_bracket_coordinates (f.getD 𝒜.inf) i) := by
        have h := (h_loc_6865 i (T.s i a)).2.2
        rw [hne_103] at h
        rw [h, hTs]
        show ((period_polynomial_bounds 𝒜 δ f).adjoint_conjugate_bracket_coordinates i).eval₂ (normalized_residue_map c x) (ρ i (s i a)) = _
        rw [← hs i a, h_loc_13510, h_loc_1433, exists_mvpolynomial_of_bivariate, exists_mvpolynomial_of_bivariate]
      exact fun j _ => by rw [e]
    · have h := (h_le_4924 a).2.1
      rw [hne_103, h_loc_16255, exists_mvpolynomial_of_bivariate] at h
      rw [← WittVector.mul_coeff_zero]
      exact congrArg (fun w : WittVector p Ω => w.coeff 0) h
  obtain ⟨c₁, hc₁, hc₀⟩ := h_loc_24499 p (PrimeLocalAnalysis.padic_matrix_set_transform p) Ω infinite_place_bounds_1 k η ζ _ (Fin M) _ T r
    (ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ (fun l => x (.inl l)) Q₀) R hn hcard h_loc_2816 h_ne_zero_997 h_loc_17562 hR1 h_le_389 h_loc_3471
  obtain ⟨R', hR', rfl⟩ := Submodule.mem_map.1 hc₁
  refine ⟨R', hR', ?_⟩
  rw [hc₀, h_loc_22088, h_loc_16566]
  rfl

end w_arith.exists_symplectic_action_with_shift.Loc
