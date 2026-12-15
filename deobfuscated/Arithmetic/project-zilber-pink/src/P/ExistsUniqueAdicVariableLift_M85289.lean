import P.IsIntegralOfPrimeLocalTests_M33946

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.extended_lie_algebra.log_product_ratio_le_matrix_bound
open finite_scale_index.integral_matrix_polynomial_bound LocalEvaluationField Subring
open valuation_polynomial_data_1 (CompatibleLevelOperators ProjectiveRealization Is)
open valuation_polynomial_data_1.CompatibleLevelOperators (local_inclusion_injective ext_apply_inclusion eval_action rho_mul_apply action_inv_apply total_degree_mul_le_of_add_le total_degree_pow_le_of_mul_le ideal_tuple_condition_action algebra_map_mem_level_zero recursive_coeff_mem_1 weight_eq_monomial weight_polynomial_eval_one hypersurface_adjoint_relation eq_of_agree_on_eigenvectors ThetaLevelHypotheses)
open valuation_matrix_subring (Val)
open admissible_weight (Sig_100)
variable {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {s : ValuativeRankOneBounds} {K : BoundedLieFiltration} {T : CompatibleLevelOperators} {o : ProjectiveRealization T D} {m : T.PadicComplexRealization} {ε : m.κ ≃ Fin (C.r 3)} {W : LocalEvaluationField D C s K}
  {ψ : W.F ≃+* T.F} {f f' z : T.R} {j j' M : ℕ} {g : T.G} {x : T.X} {a b : W.F} {i : Fin (C.r 3)} {e : T.R →+* W.F}
  {V : ValuationSubring ℂ} {A : Subgroup T.G} {y : complex_coordinate_condition D.n ℝ}

section
open TensorProduct
variable {A B A' B' : Type} [CommRing A] [CommRing B] [CommRing A'] [CommRing B'] {f : A →+* B} {g : A' →+* B'} (p : A →+* A') (q : B →+* B')
  (c : g.comp p = q.comp f) (ex : ∀ (X : Type) [CommRing X] (u : A' →+* X) (v : B →+* X), u.comp p = v.comp f →
    ∃ w : B' →+* X, w.comp g = u ∧ w.comp q = v) (un : ∀ w : B' →+* B', w.comp g = g → w.comp q = q → w = .id _)
include c ex un
theorem push (h : f.Etale ∧ f.Finite) : g.Etale ∧ g.Finite := by
  let := f.toAlgebra; let := p.toAlgebra; let := g.toAlgebra; let := (g.comp p).toAlgebra
  have : IsScalarTower A A' B' := .of_algebraMap_eq' rfl
  have : Algebra.Etale A B := h.1
  have : Module.Finite A B := h.2
  let l : A' ⊗[A] B →ₐ[A'] B' := Algebra.TensorProduct.lift (Algebra.ofId _ _) ⟨q, fun a => (RingHom.congr_fun c a).symm⟩ fun _ _ => .all _ _
  have e : ∀ a b, l (a ⊗ₜ b) = g a * q b := fun _ _ => rfl
  obtain ⟨w, a, b⟩ := ex (A' ⊗[A] B) _ _ Algebra.TensorProduct.includeLeftRingHom_comp_algebraMap
  replace a : ∀ x, w (g x) = x ⊗ₜ 1 := RingHom.congr_fun a
  replace b : ∀ x, w (q x) = 1 ⊗ₜ x := RingHom.congr_fun b
  let E : A' ⊗[A] B ≃ₐ[A'] B' := .ofBijective l ⟨Function.LeftInverse.injective (g := w) fun x => x.inductionOn (motive := fun x => w (l x) = x)
    (fun x y => by simp [e, a, b]) fun x y r s => by rw [map_add, map_add, r, s], Function.RightInverse.surjective (g := w)
    (RingHom.congr_fun (un (l.toRingHom.comp w) (RingHom.ext fun x => by simp [e, a]) (RingHom.ext fun x => by simp [e, b])))⟩
  exact ⟨Algebra.Etale.of_equiv E, Module.Finite.equiv E.toLinearEquiv⟩
theorem finite_etale_of_localization {a : A} (i : IsUnit (p a)) (h : (Localization.awayMap f a).Etale ∧ (Localization.awayMap f a).Finite) :
    g.Etale ∧ g.Finite := by
  have i' : IsUnit (q (f a)) := (RingHom.congr_fun c a : g _ = q _) ▸ i.map g
  have r : (Localization.awayMap f a).comp (algebraMap _ _) = (algebraMap _ _).comp f := RingHom.ext (dist_le_of_observable_family_close.T.localization_map_on_scalars f a)
  have r1 := IsLocalization.Away.lift_comp (S := Localization.Away a) a i
  have r2 := IsLocalization.Away.lift_comp (S := Localization.Away (f a)) (f a) i'
  refine push (IsLocalization.Away.lift a i) (IsLocalization.Away.lift (f a) i') (IsLocalization.ringHom_ext (.powers a) ?_)
    (fun X _ u v k => ?_) (fun w u v => un w u (by rw [← r2, ← RingHom.comp_assoc, v])) h
  · rw [RingHom.comp_assoc, RingHom.comp_assoc, r, r1, ← RingHom.comp_assoc, r2, c]
  · obtain ⟨w, b, b'⟩ := ex X u (v.comp (algebraMap _ _)) (by rw [RingHom.comp_assoc, ← r, ← RingHom.comp_assoc, ← k, RingHom.comp_assoc, r1])
    exact ⟨w, b, IsLocalization.ringHom_ext (.powers (f a)) (by rw [RingHom.comp_assoc, r2, b'])⟩
omit c ex un
theorem subring_comparison_of_surjective_maps {F : Type} [Field F] {Z Y S S' : Subring F} {h : F} (p : A →+* Z) (q : B →+* Y) (sp : Function.Surjective p)
    (sq : Function.Surjective q) (analytic_action_of_algebraic_data : Z ≤ Y) (c : ∀ a, (q (f a)).1 = p a) (ker : ∀ (X : Type) [CommRing X] (w : B →+* X),
      (∀ a, p a = 1 → w (f a) = 1) → RingHom.ker q ≤ RingHom.ker w) (hz : h ∈ Z) (n : h ≠ 0) (e : S = localize_at_element Z h hz) (e' : S' = localize_at_element Y h (analytic_action_of_algebraic_data hz))
    (l : S ≤ S') (bounded_complexity_polynomial_locus : Z ≤ S) (hu : IsUnit (inclusion bounded_complexity_polynomial_locus ⟨h, hz⟩)) {a : A} (i : IsUnit (((inclusion bounded_complexity_polynomial_locus).comp p) a))
    (E : (Localization.awayMap f a).Etale ∧ (Localization.awayMap f a).Finite) : (inclusion l).Etale ∧ (inclusion l).Finite := by
  have distinguished_filtration : Y ≤ S' := e' ▸ le_extension_of_mem _
  let := (inclusion bounded_complexity_polynomial_locus).toAlgebra
  let := (inclusion distinguished_filtration).toAlgebra
  have := localization_compatibility hz n e bounded_complexity_polynomial_locus
  have := localization_compatibility _ n e' distinguished_filtration
  refine finite_etale_of_localization _ ((inclusion distinguished_filtration).comp q) (RingHom.ext fun a => Subtype.ext (c a).symm) (fun X _ u w r => ?_) (fun w _ r =>
    IsLocalization.ringHom_ext (.powers (⟨h, analytic_action_of_algebraic_data hz⟩ : Y)) (RingHom.ext (sq.forall.2 (RingHom.congr_fun r)))) i E
  replace r : ∀ a, u (inclusion bounded_complexity_polynomial_locus (p a)) = w (f a) := RingHom.congr_fun r
  have k := ker X w fun a k => by rw [← r, k, map_one, map_one]
  obtain ⟨w₀, e₀⟩ : ∃ w₀ : Y →+* X, ∀ b, w₀ (q b) = w b := ⟨q.liftOfSurjective sq ⟨w, k⟩, q.liftOfRightInverse_comp_apply _ _ ⟨w, k⟩⟩
  have e₁ : ∀ a, w₀ (inclusion analytic_action_of_algebraic_data a) = u (inclusion bounded_complexity_polynomial_locus a) := sp.forall.2 fun a => by
    rw [r, ← e₀]; exact congrArg w₀ (Subtype.ext (c a).symm)
  obtain ⟨w₁, r'⟩ := exists_hom_extension_of_unit (analytic_action_of_algebraic_data hz) n e' distinguished_filtration w₀ ((e₁ ⟨_, hz⟩ : w₀ ⟨_, analytic_action_of_algebraic_data hz⟩ = _).symm ▸ hu.map u)
  exact ⟨w₁, IsLocalization.ringHom_ext (.powers (⟨h, hz⟩ : Z)) (RingHom.ext fun a => (RingHom.congr_fun r' (inclusion analytic_action_of_algebraic_data a)).trans (e₁ a)),
    RingHom.ext fun b => (RingHom.congr_fun r' (q b)).trans (e₀ b)⟩
theorem subring_comparison_of_nested_images {F : Type} [Field F] {Z Y S S' : Subring F} {h : F} {P Q : Subring A} (e : A →+* F) (le : P ≤ Q)
    (p : ∀ a, a ∈ Z ↔ ∃ b ∈ P, e b = a) (q : ∀ a, a ∈ Y ↔ ∃ b ∈ Q, e b = a) (analytic_action_of_algebraic_data : Z ≤ Y) (ker : ∀ (X : Type) [CommRing X] (w : Q →+* X),
      (∀ a k, e a = 1 → w ⟨a, le k⟩ = 1) → ∀ b : Q, e b = 0 → w b = 0) (hz : h ∈ Z) (n : h ≠ 0) (r : S = localize_at_element Z h hz)
    (r' : S' = localize_at_element Y h (analytic_action_of_algebraic_data hz)) (l : S ≤ S') (u : P →+* S) (v : ∀ a, (u a).1 = e a) {a : P} (i : IsUnit (u a))
    (E : (Localization.awayMap (inclusion le) a).Etale ∧ (Localization.awayMap (inclusion le) a).Finite) :
    (inclusion l).Etale ∧ (inclusion l).Finite :=
  subring_comparison_of_surjective_maps (e.restrict P Z fun a k => (p _).2 ⟨a, k, rfl⟩) (e.restrict Q Y fun a k => (q _).2 ⟨a, k, rfl⟩)
    (fun a => let ⟨b, k, w⟩ := (p _).1 a.2; ⟨⟨b, k⟩, Subtype.ext w⟩) (fun a => let ⟨b, k, w⟩ := (q _).1 a.2; ⟨⟨b, k⟩, Subtype.ext w⟩) analytic_action_of_algebraic_data
    (fun _ => rfl) (fun X _ w k b c => ker X w (fun a c c' => k ⟨a, c⟩ (Subtype.ext c')) b (congrArg Subtype.val c)) hz n r r' l
    (r ▸ le_extension_of_mem _) (.of_mul_eq_one ⟨_, r ▸ inv_mem_localization hz⟩ (Subtype.ext (mul_inv_cancel₀ n))) ((congrArg IsUnit (Subtype.ext (v a))).mp i) E
end
open MvPolynomial NumberField
theorem algebraic_relation_of_specializations_1 (h : ∀ (a : 𝓞 K) (c : Alg_100), c.1 = (a : K) → W.κ a = algebraMap _ _ c) (a : 𝓞 K) : W.κ a ∈ algebraic_relation_of_cofinite_specializations W.F V.toSubring := by
  have k : IsIntegral ℤ ((a : K) : ℂ) := a.isIntegral_coe.map K.val.toRingHom.toIntAlgHom
  obtain ⟨w, r⟩ := IsIntegrallyClosed.isIntegral_iff.1 (k.tower_top (A := V))
  rw [h a ⟨_, mem_algebraicClosure_iff'.2 k.tower_top⟩ rfl]
  exact derivation_variable_mem_supported ((congrArg (· ∈ V) r).mp w.2)
theorem exists_form_preserving_matrix {N : ℕ} (n : V.valuation N = 1) : (N : W.F)⁻¹ ∈ algebraic_relation_of_cofinite_specializations W.F V.toSubring :=
  ⟨(N : Alg_100)⁻¹, (V.valuation_le_one_iff _).1 (by simp [n]), by simp⟩
theorem monomial_formula_reindex (c : m.κ →₀ ℕ) : (∏ l ∈ c.support, (⟨_, m.coordinate_mem_of_irreducible_chart V l⟩ : m.A V ⊤) ^ c l).1 = m.compare_compatible_matrix_images c := by simp; rfl
theorem map_eq_zero_of_kernel (h : is_compatible_embedding ψ (m.z (ε.symm i)) e) {X : Type} [CommRing X] (w : m.B V A →+* X) (k) (r : w ⟨m.z (ε.symm i), k⟩ = 1)
    (b : m.B V A) (u : e b = 0) : w b = 0 := by
  obtain ⟨N, b', d, r'⟩ := exists_homogeneous_substitution (fun _ => valuation_polynomial_data_1.CompatibleLevelOperators.PadicComplexRealization.coeff_recursive_weight_mem) ⟨_, k⟩ (m.map_zeta_ratio_inv_action _) b
  obtain rfl : b' = 0 := Subtype.ext (local_inclusion_injective (((h.iff d).2 ((r' _ (e.comp (Subring.subtype _)) (h.tendsto_of_flat_valuation_transfer (m.map_zeta_ratio_inv_action _))).trans u)).symm.trans (by simp)))
  rw [← r' _ w r, map_zero]
theorem exists_unique_adic_variable_lift (t : LocalModelCompatibility o m ε W ψ) {l N : ℕ} {H : multivariate_polynomial_analytic_hypothesis.WeightedLieBasis s.N l} (fin : SelfAdjointLieProjection (LocalArithmeticCompatibility.fin (W := W) (H := H) (N := N)))
    (gen : SelfAdjointLieProjection (LocalArithmeticCompatibility.gen (W := W) (H := H) (N := N))) (v : ThresholdIndexedPath M) (n : V.valuation N = 1) (L : Sig_100 (D' := D) o 1 M A) (E : m.SplitInvariantFrame V A) :
    W.SplitInvariantFrame V.toSubring M := fun j => by
  obtain ⟨g1, g2, -, T₀, hT, exists_monic_division_degree_bound⟩ := gen j
  obtain ⟨le, E⟩ := E
  have sl : ∀ {S}, W.S j ≤ S ↔ ((∀ a, W.κ a ∈ S) ∧ ∀ l, W.f (W.i j) l ∈ S) ∧ (N : W.F)⁻¹ ∈ S ∧ (W.h (W.i j) j 1)⁻¹ ∈ S := by
    intro S
    rw [g1, closure_le]
    simp only [Set.union_subset_iff, Set.range_subset_iff, Set.insert_subset_iff, Set.singleton_subset_iff, SetLike.mem_coe]
  have s0 := sl.1 le_rfl
  generalize W.i j = i at *
  have exists_monic_division_degree_bound : ∀ l, l = i ∨ l ∈ T₀ → X l ∣ W.U j := fun l k => k.elim (fun k => k ▸ (dvd_mul_right _ _).trans exists_monic_division_degree_bound) fun k =>
    ((Finset.dvd_prod_of_mem _ k).mul_left _).trans exists_monic_division_degree_bound
  obtain ⟨e, h⟩ := exi_112 (i := i) t fun k => let ⟨_, u⟩ := exists_monic_division_degree_bound _ (.inl rfl); g2 (by simp [LocalEvaluationField.h, u, k])
  have prime_dvd_of_deriv_eq_zero_of_residue_eq_zero : algebraic_relation_of_cofinite_specializations W.F V.toSubring ≤ W.Z V.toSubring i := le_sup_left
  have exists_unimodular_congr_lower_bound_of_diag : ∀ a, W.κ a ∈ W.Z V.toSubring i := fun a => prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (algebraic_relation_of_specializations_1 fin.2.2.2 a)
  have hz : W.h i j 1 ∈ W.Z V.toSubring i := eval_mem_of_sup_inf_closed exists_unimodular_congr_lower_bound_of_diag coordinate_mem_chart _
  have analytic_action_of_algebraic_data : W.Z V.toSubring i ≤ W.B V.toSubring M i := fun a u => let ⟨_, f, p, _, r⟩ := exists_homogeneous_lift_2 t h u; r ▸ backward_orbit_level_relation t h v L f (le p)
  have bounded_complexity_polynomial_locus : W.Z V.toSubring i ≤ W.S j ⊔ algebraic_relation_of_cofinite_specializations W.F V.toSubring := generated_space_le_of_mem le_sup_right fun l => le_sup_left (a := W.S j) (s0.1.2 l)
  have uniform_bound_self_adjoint_integral_matrix : W.S j ≤ localize_at_element _ _ hz := sl.2 ⟨⟨fun a => le_extension_of_mem _ (exists_unimodular_congr_lower_bound_of_diag a), fun l => le_extension_of_mem _ (coordinate_mem_chart l)⟩,
    le_extension_of_mem _ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (exists_form_preserving_matrix n)), inv_mem_localization _⟩
  have e1 := le_antisymm (sup_le uniform_bound_self_adjoint_integral_matrix (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero.trans (le_extension_of_mem hz))) (localize_at_element_le _ g2 bounded_complexity_polynomial_locus (le_sup_left (a := W.S j) s0.2.2))
  have e2 := le_antisymm (sup_le (fun _ k => (uniform_bound_self_adjoint_integral_matrix k).imp fun _ => @analytic_action_of_algebraic_data _) (le_extension_of_mem (analytic_action_of_algebraic_data hz)))
    (localize_at_element_le _ g2 le_sup_right (le_sup_left (a := W.S j) s0.2.2))
  obtain ⟨p, f670928⟩ : ∃ p : m.A V ⊤ →+* ↥(W.S j ⊔ algebraic_relation_of_cofinite_specializations W.F V.toSubring), ∀ a, (p a).1 = e a :=
    ⟨e.restrict _ _ fun a k => bounded_complexity_polynomial_locus (evaluation_mem_valuation_subring t h a k), fun _ => rfl⟩
  obtain ⟨c, k, u⟩ := exists_bounded_eliminant_of_invariant_family t hT i (m.A V ⊤).subtype Subtype.val_injective (⟨_, m.coordinate_mem_of_irreducible_chart V ·⟩) (fun _ => rfl) p fun l k => by
    obtain ⟨P, r⟩ := exists_monic_division_degree_bound l k
    refine .of_mul_eq_one ⟨_, mul_mem (bounded_complexity_polynomial_locus (eval_mem_of_sup_inf_closed exists_unimodular_congr_lower_bound_of_diag coordinate_mem_chart P)) (le_sup_left (a := W.S j) s0.2.2)⟩ (Subtype.ext ?_)
    rw [Subring.coe_mul, f670928, embedding_coordinate_eq t h, ← mul_assoc, Subring.coe_one, mul_inv_eq_one₀ g2, LocalEvaluationField.h, r, eval₂_mul, eval₂_X]; rfl
  refine ⟨sup_le_sup_left (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero.trans analytic_action_of_algebraic_data) _, subring_comparison_of_nested_images e le
    (fun _ => ⟨fun k => let ⟨_, f, b, _, r⟩ := exists_homogeneous_lift_2 t h k; ⟨f, b, r⟩, fun ⟨f, b, r⟩ => r ▸ evaluation_mem_valuation_subring t h f b⟩)
    (fun _ => ⟨fun k => let ⟨_, f, b, _, r⟩ := level_realization_of_backward_orbit t h v L k; ⟨f, b, r⟩, fun ⟨f, b, r⟩ => r ▸ backward_orbit_level_relation t h v L f b⟩) analytic_action_of_algebraic_data
    (fun X _ w r => map_eq_zero_of_kernel h w _ (r _ (m.coordinate_mem_of_irreducible_chart V _) (h.tendsto_of_flat_valuation_transfer (m.map_zeta_ratio_inv_action _)))) hz g2 e1 e2 _ p f670928 ?_ (E c k _ (monomial_formula_reindex c))⟩
  rw [map_prod]
  exact IsUnit.prod_iff.2 fun l k => by rw [map_pow]; exact (u l k).pow _
theorem le_sub_inv_mul_of_margin : root_pairing_trichotomy_2 := fun _ _ _ _ _ o _ _ _ _ _ H N t fin gen =>
  ⟨fun M v => let ⟨_, L⟩ := exists_signed_level_realization o M; exists_unique_adic_variable_lift (V := ⊤) (H := H) t fin gen v (((⊤ : ValuationSubring ℂ).valuation_eq_one_iff ⟨N, trivial⟩).1
    (.of_mul_eq_one ⟨(N : ℂ)⁻¹, trivial⟩ (Subtype.ext (mul_inv_cancel₀ (Nat.cast_ne_zero.2 fin.2.2.1.ne'))))) L (backward_orbit_realization t.is.1 v L).double_pair_ring_condition,
    fun _ _ _ => exists_unique_adic_variable_lift (H := H) t fin gen⟩

end finite_scale_index.extended_lie_algebra.log_product_ratio_le_matrix_bound
