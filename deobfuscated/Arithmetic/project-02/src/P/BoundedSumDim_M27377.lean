import P.IntermediatePolynomialMatrixBound_M19524

noncomputable section

namespace w_arith.EffectiveForm_1

open ValuedFieldExtensions_5 ValuedFieldExtensions_5.Data_1 ValuedFieldExtensions_5.wit_100.SignedPairingIdentities FiniteMatrix_1
open ValuedFieldExtensions_5.RingExpr (valuation_constant)

namespace MatrixFiniteSum

variable {P : Type} [Pol_100 P] {V : P → Type} (al : PolynomialPullbackAxioms) (local_congruence_of_intertwining : RationalSpanRules) (mm : projective_image_intermediate_field_condition) (transport_cartan_weight : rational_adjoint_span_of_weights)
  {g r s M : P → ℕ}

theorem bounded_sum_dim (hg : SublatticeShiftAndTailConditions g) (w : ℕ) : SublatticeShiftAndTailConditions fun π => dim (g π) w := (SublatticeShiftAndTailConditions.const _).mul hg.fg_adjoin_and_is_transcendence_basis

theorem stabilizer_growth (hr : SublatticeShiftAndTailConditions r) (hM : SublatticeShiftAndTailConditions M) : subgroup_growth_condition fun π => FiniteIndexStabilizerSubgroup (r π) (M π) :=
  ((subgroup_growth_condition.fin hr).subgroup_growth_imp (subgroup_growth_condition.fin hM)).witt_filtration_finset_prod (subgroup_growth_condition.fin hr)

include al

theorem parametric_polynomial_lattice (hr : SublatticeShiftAndTailConditions r) (A A' : ∀ π, Matrix (Fin (r π)) (Fin (M π)) (V π)) (x : ∀ π, FiniteIndexStabilizerSubgroup (r π) (M π))
    (j : ∀ π, Fin (M π)) : NaturalScalarFamilyCondition V fun π τ => siegel_lattice_integrality ((A π).map τ.φ) ((A' π).map τ.φ) (x π) (j π) :=
  al.det (M := fun π τ => (((A π).map τ.φ).submatrix id (x π).1).updateCol (x π).2 fun l => (A' π).map τ.φ l (j π))
    hr fun _ _ ρ _ i => parametric_polynomial_matrix_entry al (fun π τ => ((A (ρ π)).map τ.φ).submatrix id (x (ρ π)).1)
      (fun π τ l => (A' (ρ π)).map τ.φ l (j (ρ π))) _ _ _
      (al.atom fun π => A (ρ π) (i π).1 ((x (ρ π)).1 (i π).2)) (al.atom fun π => A' (ρ π) (i π).1 (j (ρ π)))

theorem parametric_polynomial_data_row (hg : SublatticeShiftAndTailConditions g) (z : ∀ π, RootEnumerationCertificate (V π) (g π) (s π) (M π)) (t : ∀ π, IndicatorDecomposition (g π) (M π))
    (j : ∀ π, Fin (M π)) : NaturalScalarFamilyCondition V fun π τ => ((z π).map τ.φ).row (t π) (j π) :=
  have h := bounded_sum_dim hg
  al.mul (al.sub
    (al.mul (parametric_polynomial_lattice al (h 7) (fun π => (z π).B) (fun π => (z π).B) (fun π => (t π).1) j)
      (parametric_polynomial_lattice al (h 7) (fun π => (z π).B) (fun π => (z π).B') (fun π => (t π).2.1) j))
    (al.mul (parametric_polynomial_lattice al (h 7) (fun π => (z π).B) (fun π => (z π).B) (fun π => (t π).2.1) j)
      (parametric_polynomial_lattice al (h 7) (fun π => (z π).B) (fun π => (z π).B') (fun π => (t π).1) j)))
    (parametric_polynomial_lattice al (h 17) (fun π => (z π).C) (fun π => (z π).C) (fun π => (t π).2.2) j)

include local_congruence_of_intertwining transport_cartan_weight

theorem stabilizer_rational_adjoint_span (hr : SublatticeShiftAndTailConditions r) (hs : SublatticeShiftAndTailConditions s) (hM : SublatticeShiftAndTailConditions M) (A : ∀ π, Matrix (Fin (r π)) (Fin (M π)) (V π))
    (b : ∀ π, Fin (s π) → V π) (ξ : ∀ π, Fin (M π) → V π) (w : ℕ) (x : ∀ π, FiniteIndexStabilizerSubgroup (r π) (M π)) :
    Mat_100 V fun π τ => bounded_doubled_coordinates τ.v ((A π).map τ.φ) (wt τ.v (fun i => τ.φ (b π i)) (fun i => τ.φ (ξ π i)) w) (x π) :=
  local_congruence_of_intertwining.inv (local_congruence_of_intertwining.many (f := fun π τ j => τ.v (siegel_lattice_integrality ((A π).map τ.φ) ((A π).map τ.φ) (x π) j) *
    wt τ.v (fun i => τ.φ (b π i)) (fun i => τ.φ (ξ π i)) w j) (subgroup_growth_condition.fin hM) fun _ _ ρ hρ j => local_congruence_of_intertwining.mul
      (local_congruence_of_intertwining.atom (parametric_polynomial_lattice al (hr.comp hρ) (fun π => A (ρ π)) (fun π => A (ρ π)) (fun π => x (ρ π)) j))
      (transport_cartan_weight _ _ _ _ (fun _ => w) (fun π => b (ρ π)) (fun π => ξ (ρ π)) j (hs.comp hρ) (.const w))).1

theorem rational_adjoint_span_eigenvalue (hg : SublatticeShiftAndTailConditions g) (hs : SublatticeShiftAndTailConditions s) (hM : SublatticeShiftAndTailConditions M) (z : ∀ π, RootEnumerationCertificate (V π) (g π) (s π) (M π))
    (t : ∀ π, IndicatorDecomposition (g π) (M π)) : Mat_100 V fun π τ => ((z π).map τ.φ).exists_integral_eigenvalue_bound τ.v (t π) :=
  have h := bounded_sum_dim hg
  local_congruence_of_intertwining.mul (local_congruence_of_intertwining.mul
    (stabilizer_rational_adjoint_span al local_congruence_of_intertwining transport_cartan_weight (h 7) hs hM (fun π => (z π).B) (fun π => (z π).b) (fun π => (z π).ξ) 7 fun π => (t π).1)
    (stabilizer_rational_adjoint_span al local_congruence_of_intertwining transport_cartan_weight (h 7) hs hM (fun π => (z π).B) (fun π => (z π).b) (fun π => (z π).ξ) 7 fun π => (t π).2.1))
    (stabilizer_rational_adjoint_span al local_congruence_of_intertwining transport_cartan_weight (h 17) hs hM (fun π => (z π).C) (fun π => (z π).b) (fun π => (z π).ξ) 17 fun π => (t π).2.2)

include mm

omit al local_congruence_of_intertwining in
theorem matrix_family_span_bound (hr : SublatticeShiftAndTailConditions r) (hs : SublatticeShiftAndTailConditions s) (hM : SublatticeShiftAndTailConditions M) (z : ∀ π, RootEnumerationCertificate (V π) (g π) (s π) (M π)) (w : ℕ)
    (A : ∀ π (τ : supported_on (V π)), Matrix (Fin (r π)) (Fin (M π)) τ.k)
    (hA : uniform_family_property (fun π => Fin (r π) × Fin (M π)) fun _ _ ρ j =>
      NaturalScalarFamilyCondition (fun π => V (ρ π)) fun π τ => A (ρ π) τ (j π).1 (j π).2) :
    Mat_100 V fun π τ => valuation_constant τ.v (A π τ) (wt τ.v ((z π).map τ.φ).b ((z π).map τ.φ).ξ w) :=
  (mm P V _ r A (fun π τ => wt τ.v ((z π).map τ.φ).b ((z π).map τ.φ).ξ w) hr (subgroup_growth_condition.fin hM) hA fun _ _ ρ hρ j =>
    transport_cartan_weight _ _ _ _ (fun _ => w) (fun π => (z (ρ π)).b) (fun π => (z (ρ π)).ξ) j (hs.comp hρ) (.const w)).1

theorem rational_adjoint_span_right_inverse (hg : SublatticeShiftAndTailConditions g) (hs : SublatticeShiftAndTailConditions s) (hM : SublatticeShiftAndTailConditions M) (z : ∀ π, RootEnumerationCertificate (V π) (g π) (s π) (M π)) :
    Mat_100 V fun π τ => ((z π).map τ.φ).exi_138 τ.v :=
  have h := bounded_sum_dim hg
  (local_congruence_of_intertwining.many (I := fun π => Fin (dim (g π) 32) → IndicatorDecomposition (g π) (M π))
    (f := fun π τ a => valuation_constant τ.v (((z π).map τ.φ).row.submatrix a id) (wt τ.v ((z π).map τ.φ).b ((z π).map τ.φ).ξ 32) *
      ∏ i, ((z π).map τ.φ).exists_integral_eigenvalue_bound τ.v (a i))
    ((subgroup_growth_condition.fin (h 32)).subgroup_growth_imp ((stabilizer_growth (h 7) hM).witt_filtration_finset_prod ((stabilizer_growth (h 7) hM).witt_filtration_finset_prod (stabilizer_growth (h 17) hM))))
    fun _ _ ρ hρ a => local_congruence_of_intertwining.mul
      (matrix_family_span_bound mm transport_cartan_weight ((h 32).comp hρ) (hs.comp hρ) (hM.comp hρ) (fun π => z (ρ π)) 32
        (fun π τ => ((z (ρ π)).map τ.φ).row.submatrix (a π) id) fun _ _ ρ' h_loc_17569 j =>
          parametric_polynomial_data_row al (hg.comp (hρ.comp h_loc_17569)) (fun π => z (ρ (ρ' π))) (fun π => a (ρ' π) (j π).1) fun π => (j π).2)
      ((local_congruence_of_intertwining.many (f := fun π τ i => ((z (ρ π)).map τ.φ).exists_integral_eigenvalue_bound τ.v (a π i)) (subgroup_growth_condition.fin ((h 32).comp hρ))
        fun _ _ ρ' h_loc_17569 i => rational_adjoint_span_eigenvalue al local_congruence_of_intertwining transport_cartan_weight (hg.comp (hρ.comp h_loc_17569)) (hs.comp (hρ.comp h_loc_17569)) (hM.comp (hρ.comp h_loc_17569))
          (fun π => z (ρ (ρ' π))) fun π => a (ρ' π) (i π)).2.2 fun _ => Finset.univ)).1

end MatrixFiniteSum

open MatrixFiniteSum in
theorem polynomial_matrix_relation : intermediate_polynomial_condition_26 := fun al local_congruence_of_intertwining tr mm transport_cartan_weight _ _ _ _ _ _ z hg hs hM =>
  ⟨tr.neg (tr.log (matrix_family_span_bound mm transport_cartan_weight hg hs hM z 1 (fun π τ => (z π).V₁.map τ.φ) fun _ _ ρ _ j =>
      al.atom fun π => (z (ρ π)).V₁ (j π).1 (j π).2)),
    tr.neg (tr.log (matrix_family_span_bound mm transport_cartan_weight (bounded_sum_dim hg 2) hs hM z 2 (fun π τ => (z π).V₂.map τ.φ) fun _ _ ρ _ j =>
      al.atom fun π => (z (ρ π)).V₂ (j π).1 (j π).2)),
    tr.max tr.zero (tr.neg (tr.log (rational_adjoint_span_right_inverse al local_congruence_of_intertwining mm transport_cartan_weight hg hs hM z)))⟩

end w_arith.EffectiveForm_1
