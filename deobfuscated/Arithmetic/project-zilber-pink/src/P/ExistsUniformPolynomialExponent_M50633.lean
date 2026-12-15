import P.AnalyticAtOfLocalCondition_M64508
import P.PolynomialOfNumberFieldPrime_M56391

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace finite_scale_index.E
open Pointwise
theorem exists_prime_parameter_bound (n l : ℕ) [Fact l.Prime] : ∃ c ≤ l ^ (n * n), PolynomialMethods.NumberFieldPolynomials_5.prime_indexed_data n l c := ⟨l ^ (n * n), le_rfl, fun G _ ϱ ξ G₂ s hN ⟨g₀, h₀, n₀⟩ => by
  obtain ⟨A, eA⟩ : ∃ A, A = Submodule.span ℤ_[l] (ϱ '' G₂) := ⟨_, rfl⟩
  have eventually_eq_chart_transition : ∀ g ∈ G₂, ϱ g ∈ A := fun g h => eA ▸ Submodule.subset_span ⟨g, h, rfl⟩
  have ind : ∀ (W : Type) [AddCommGroup W] [Module ℤ_[l] W] (f : Matrix (Fin n) (Fin n) ℤ_[l] →ₗ[ℤ_[l]] W)
      (B : Submodule ℤ_[l] W), (∀ g ∈ G₂, f (ϱ g) ∈ B) → ∀ a ∈ A, f a ∈ B := fun W _ _ f B h a ha =>
    (Submodule.span_le (p := B.comap f)).2 (by rintro _ ⟨g, b, rfl⟩; exact h g b) (eA ▸ ha)
  have image_mem_of_dual_frames : ∀ g ∈ G₂, ∀ a ∈ A, ϱ g * a ∈ A := fun g h => ind _ (LinearMap.mulLeft _ (ϱ g)) A fun g' h' => by
    simpa using eventually_eq_chart_transition _ (G₂.mul_mem h h')
  have isa_101 : ∀ g, ∀ a ∈ A, ϱ g * a * ϱ g⁻¹ ∈ A := fun g =>
    ind _ (LinearMap.mulRight _ (ϱ g⁻¹) ∘ₗ LinearMap.mulLeft _ (ϱ g)) A fun g' h' => by simpa using eventually_eq_chart_transition _ (hN.conj_mem _ h' g)
  have q : ∀ g ∈ G₂, ∀ g', ∀ a ∈ A, ϱ g' = ϱ g + (l : ℤ_[l]) • a → ∃ a ∈ A, ϱ (g⁻¹ * g') = 1 + (l : ℤ_[l]) • a :=
    fun g h g' a ha e => ⟨_, image_mem_of_dual_frames _ (G₂.inv_mem h) a ha, by rw [map_mul, e, mul_add, ← map_mul, inv_mul_cancel, map_one,
      Matrix.mul_smul]⟩
  let N : Subgroup G :=
    { carrier := {g | g ∈ G₂ ∧ ∃ a ∈ A, ϱ g = 1 + (l : ℤ_[l]) • a}
      mul_mem' := fun {g g'} ⟨h, a, ha, e⟩ ⟨h', a', ha', e'⟩ => ⟨G₂.mul_mem h h', a + ϱ g * a', add_mem ha (image_mem_of_dual_frames g h a' ha'), by
        rw [map_mul, e', mul_add, mul_one, Matrix.mul_smul, smul_add, ← add_assoc, ← e]⟩
      one_mem' := ⟨G₂.one_mem, 0, zero_mem _, by simp⟩
      inv_mem' := fun {g} ⟨h, a, ha, e⟩ => ⟨G₂.inv_mem h, by simpa using q g h 1 (-a) (neg_mem ha) (by simp [e])⟩ }
  obtain ⟨_, ⟨g₁, h₁, rfl⟩, exi_136⟩ := wellFounded_dvdNotUnit.has_min ((fun g => ξ (ϱ (s * g))) '' G₂) ⟨_, g₀, h₀, rfl⟩
  have exists_monic_division_degree_bound : ∀ g ∈ G₂, ξ (ϱ (s * g₁)) ∣ ξ (ϱ (s * g)) := fun g h => by_contra fun c => exi_136 _ ⟨g, h, rfl⟩
    (dvdNotUnit_of_dvd_of_not_dvd ((ValuationRing.dvd_total _ _).resolve_left c) c)
  obtain ⟨k, hk⟩ := (Ideal.span {(l : ℤ_[l])}).exists_pow_inf_eq_pow_smul A
  have : Module.Finite ℤ_[l] A := Module.Finite.iff_fg.2 (IsNoetherian.noetherian A)
  let b := Module.finBasis ℤ_[l] A
  have inj : Function.Injective fun (x : G₂ ⧸ N.subgroupOf G₂) i => PadicInt.toZMod (b.repr ⟨_, eventually_eq_chart_transition _ x.out.2⟩ i) :=
    fun x y e => by
      have : ∀ i, (l : ℤ_[l]) ∣ b.repr (⟨_, eventually_eq_chart_transition _ y.out.2⟩ - ⟨_, eventually_eq_chart_transition _ x.out.2⟩) i := fun i => by
        rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod, RingHom.mem_ker,
          map_sub, Finsupp.sub_apply, map_sub, sub_eq_zero]
        exact (congrFun e i).symm
      choose t ht using this
      have e2 : (⟨_, eventually_eq_chart_transition _ y.out.2⟩ - ⟨_, eventually_eq_chart_transition _ x.out.2⟩ : A) = (l : ℤ_[l]) • b.equivFun.symm t :=
        b.equivFun.injective (funext fun i => by rw [map_smul, LinearEquiv.apply_symm_apply]; exact ht i)
      rw [← x.out_eq, ← y.out_eq]
      exact QuotientGroup.eq.2 ⟨(x.out⁻¹ * y.out).2, q _ x.out.2 _ _ (b.equivFun.symm t).2
        (eq_add_of_sub_eq' (congrArg Subtype.val e2))⟩
  have fin := Finite.of_injective _ inj
  refine ⟨g₁, h₁, N, k + 1, ⟨fun g ⟨h, a, ha, e⟩ g' => ⟨hN.conj_mem g h g', _, isa_101 g' a ha, ?_⟩⟩, fun _ h => h.1,
    Nat.card_pos.ne', (Nat.card_le_card_of_injective _ inj).trans ?_, fun g h d => ⟨h, ?_⟩, fun g ⟨_, a, ha, e⟩ => ?_⟩
  · rw [map_mul, map_mul, e, mul_add, add_mul, mul_one, ← map_mul, mul_inv_cancel, map_one, Matrix.mul_smul, Matrix.smul_mul]
  · rw [Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card, Fintype.card_fin]
    exact Nat.pow_le_pow_right (Fact.out : l.Prime).pos (A.finrank_le.trans (by simp [Module.finrank_matrix]))
  · choose y hy using d
    have m := (hk (k + 1) k.le_succ).le ⟨show ϱ g - 1 ∈ _ from (show ϱ g - 1 = (l : ℤ_[l]) ^ (k + 1) • Matrix.of y from
      Matrix.ext hy) ▸ Submodule.smul_mem_smul (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) _) trivial,
      sub_mem (eventually_eq_chart_transition g h) (map_one ϱ ▸ eventually_eq_chart_transition 1 G₂.one_mem)⟩
    rw [Nat.add_sub_cancel_left, pow_one, Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists] at m
    obtain ⟨a, ha, e⟩ := m
    exact ⟨a, ha.2, eq_add_of_sub_eq' e.symm⟩
  · obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.1 (ind _ (ξ ∘ₗ LinearMap.mulLeft _ (ϱ s)) (Ideal.span {ξ (ϱ (s * g₁))})
      (fun g h => Ideal.mem_span_singleton.2 (by simpa using exists_monic_division_degree_bound g h)) _ (image_mem_of_dual_frames g₁ h₁ a ha))
    replace ht : ξ (ϱ (s * g₁) * a) = ξ (ϱ (s * g₁)) * t := by rw [← ht, ϱ.map_mul, mul_assoc]; rfl
    rw [ϱ.map_mul (s * g₁), e, mul_add, mul_one, Matrix.mul_smul, map_add, map_smul, ht, smul_eq_mul, mul_left_comm, ← mul_one_add]
    refine mul_ne_zero (ne_zero_of_dvd_ne_zero n₀ (exists_monic_division_degree_bound g₀ h₀)) fun z => (PadicInt.prime_p (p := l)).not_dvd_one ⟨-t, ?_⟩
    linear_combination z⟩
end finite_scale_index.E
namespace finite_scale_index.integral_polynomial_hypothesis
open Matrix NumberField Module
open L (SurjectiveParabolicLieEndomorphism)
open multivariate_polynomial_analytic_hypothesis (Pad_200 pairing_condition_of_abs_det_le polynomial_ideal_point_set_condition Ari_100 SiegelGeneratorStep)
open E (Equ_100 embedded_point_condition complex_linear_map_of_rational conjugate_orbit_condition analytic_matrix_condition_17)
open indexed_polynomial_row hiding PadicComplexValuation GeneralPosition_1 WeightFiltrationSplitting
open finitary_prime_condition (Val SeparatingLevelCoordinates PadicComplexValuation WeightedIrreducibilityBounds ZeroFreePolydisc EquivariantProjection)
theorem prime_polynomial_degree_estimate (hN : number_field_prime_condition) (κ : Type) [Fintype κ] [DecidableEq κ] (l : ℕ) [Fact l.Prime] (d s : ℕ) :
    ∃ c ≤ l ^ ((Fintype.card κ + 1) ^ (s * d) * (Fintype.card κ + 1) ^ (s * d)), PolynomialMethods.NumberFieldPolynomials_5.prime_indexed_valuation_specialization κ l d s c := by
  have h_loc_17465 : ∀ (n l : ℕ) [Fact l.Prime] (i : ℚ_[l] →+* ℂ) (g : Matrix (Fin n) (Fin n) ℚ_[l]),
      (∀ a b, ‖(g - 1) a b‖ ≤ ‖(l : ℚ_[l])‖ ^ 2) → IsUnit g → ∀ m : ℕ, 0 < m → g.map i ∈ Algebra.adjoin ℂ {g.map i ^ m} :=
    fun n l _ i g hg hu m hm => (hN n).2.2 (g.map i) m (hu.map (RingHom.mapMatrix i)) ((hN n).1 l i g hg) hm
  obtain ⟨c, hb, hc⟩ := E.exists_prime_parameter_bound (Fintype.card (Fin (s * d) → Option κ)) l
  refine ⟨c, by simpa using hb, ?_⟩
  intro G _ ϱ i Q G₂ g₀ hρ hG₂ hidx hQ
  have h_loc_14326 : ‖(l : ℚ_[l])‖ ≤ 1 := by
    rw [Padic.norm_p]
    exact inv_le_one_of_one_le₀ (by exact_mod_cast (Fact.out : l.Prime).one_lt.le)
  have h_loc_5653 : 0 < ‖(l : ℚ_[l])‖ := by
    rw [Padic.norm_p]
    have : (0 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).pos
    positivity
  have h_le_6071 : ‖(l : ℚ_[l])‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) h_loc_14326
  have h_loc_576 : ∀ g a b, ‖ϱ g a b‖ ≤ 1 := by
    intro g a b
    have : ϱ g a b = (ϱ g - 1) a b + (1 : Matrix κ κ ℚ_[l]) a b := by simp
    rw [this]
    exact (Padic.nonarchimedean _ _).trans (max_le ((hρ g a b).trans h_le_6071) (norm_identity_entry_le_one a b))
  let h_loc_11324 : G → Matrix κ κ ℤ_[l] := fun g => Matrix.of fun a b => (⟨ϱ g a b, h_loc_576 g a b⟩ : ℤ_[l])
  have h_diff : ∀ g, (h_loc_11324 g).map PadicInt.Coe.ringHom = ϱ g := fun g => by ext a b; rfl
  have hinj : Function.Injective (fun M : Matrix κ κ ℤ_[l] => M.map PadicInt.Coe.ringHom) :=
    Matrix.map_injective (fun x y h => Subtype.ext h)
  let h_loc_18685 : G →* Matrix κ κ ℤ_[l] :=
    { toFun := h_loc_11324
      map_one' := hinj (by
        show (h_loc_11324 1).map _ = (1 : Matrix κ κ ℤ_[l]).map _
        rw [h_diff, map_one, Matrix.map_one _ (map_zero _) (map_one _)])
      map_mul' := fun g h => hinj (by
        show (h_loc_11324 (g * h)).map _ = (h_loc_11324 g * h_loc_11324 h).map _
        rw [h_diff, map_mul, Matrix.map_mul, h_diff, h_diff]) }
  have int_109 : ∀ g, (h_loc_18685 g).map PadicInt.Coe.ringHom = ϱ g := h_diff
  let h_loc_11591 : G →* _ := (indexed_matrix_representation κ (s * d) ℤ_[l]).comp h_loc_18685
  let h_cont_107 : G →* Matrix _ _ ℂ := (i.comp PadicInt.Coe.ringHom).mapMatrix.toMonoidHom.comp h_loc_11591
  have h_loc_10500 : ∀ g, (h_loc_11591 g).map PadicInt.Coe.ringHom = indexed_matrix_representation κ (s * d) ℚ_[l] (ϱ g) := by
    intro g
    show (indexed_matrix_representation κ (s * d) ℤ_[l] (h_loc_18685 g)).map _ = _
    rw [map_induced_matrix, int_109]
  have h_loc_19504 : ∀ g, h_cont_107 g = (indexed_matrix_representation κ (s * d) ℚ_[l] (ϱ g)).map i := by
    intro g
    show (h_loc_11591 g).map (i.comp PadicInt.Coe.ringHom) = _
    rw [← h_loc_10500, Matrix.map_map]
    rfl
  have hadj : ∀ g (m : ℕ), 0 < m → h_cont_107 g ∈ Algebra.adjoin ℂ {h_cont_107 g ^ m} := by
    intro g m hm
    rw [h_loc_19504]
    refine h_loc_17465 _ l i _ (induced_matrix_sub_one_bound _ (by positivity) h_le_6071 (ϱ g) (hρ g)) ?_ m hm
    exact (Group.isUnit g).map ((indexed_matrix_representation κ (s * d) ℚ_[l]).comp ϱ)
  have h_loc_18077 : ∀ P : MvPolynomial (κ × κ) ℂ, P.totalDegree ≤ s * d → ∃ W : Fin _ → Fin _ → ℂ,
      ∀ g, MvPolynomial.eval (fun a => i (ϱ g a.1 a.2)) P = weighted_matrix_sum_1 W (h_cont_107 g) := by
    intro P hP
    obtain ⟨w, hw⟩ := matrix_polynomial_eval_degree_bound (s * d) P hP
    refine ⟨fun P' Q' => w ((Fintype.equivFin _).symm P') ((Fintype.equivFin _).symm Q'), fun g => ?_⟩
    have h1 := hw ((ϱ g).map i)
    rw [h_loc_19504, map_induced_matrix]
    refine h1.trans ?_
    simp only [weighted_matrix_sum_1]
    refine (Fintype.sum_equiv (Fintype.equivFin _) _ _ (fun p => ?_))
    refine (Fintype.sum_equiv (Fintype.equivFin _) _ _ (fun q => ?_))
    simp [indexed_matrix_representation]
  have exists_weighted_homogeneous_monic_relation : ∀ S : Finset (Fin s), (∏ j ∈ S, Q j).totalDegree ≤ s * d := by
    intro S
    refine (MvPolynomial.totalDegree_finsetProd S Q).trans ?_
    refine (Finset.sum_le_card_nsmul S _ d (fun j _ => (hQ j).1)).trans ?_
    rw [smul_eq_mul]
    exact Nat.mul_le_mul_right d ((Finset.card_le_univ S).trans (by simp))
  have exists_residue_derivation_bounds : ∀ S : Finset (Fin s), ∃ g : G, ∀ j ∈ S, MvPolynomial.eval (fun a => i (ϱ g a.1 a.2)) (Q j) ≠ 0 := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨1, by simp⟩
    | insert j S hj ih =>
      obtain ⟨g, hg⟩ := ih
      obtain ⟨WF, h_le_1248⟩ := h_loc_18077 _ (exists_weighted_homogeneous_monic_relation S)
      have hFg : weighted_matrix_sum_1 WF (h_cont_107 g) ≠ 0 := by
        rw [← h_le_1248, map_prod]
        exact Finset.prod_ne_zero_iff.mpr hg
      obtain ⟨g₁, -, N, M, hN1, -, size_le_theta_pow, -, -, h_le_5182⟩ := exists_normal_subgroup_nonvanishing hc h_loc_11591 i WF ⊤ g (by infer_instance)
        ⟨1, Subgroup.mem_top _, by rw [mul_one]; exact hFg⟩
      haveI := hN1
      have h_loc_11437 : N.index ≠ 0 := by rwa [Subgroup.relIndex_top_right] at size_le_theta_pow
      obtain ⟨g', hg'⟩ := (hQ j).2
      obtain ⟨PolynomialMatrixIntegrals, h_le_3994⟩ := h_loc_18077 (Q j) ((hQ j).1.trans (Nat.le_mul_of_pos_left d j.pos))
      have hex : ∃ h ∈ N, weighted_matrix_sum_1 PolynomialMatrixIntegrals (h_cont_107 (g * g₁ * h)) ≠ 0 := by
        by_contra hcon
        push_neg at hcon
        have := vanishing_on_finite_index_coset h_cont_107 hadj PolynomialMatrixIntegrals N h_loc_11437 (g * g₁) hcon ((g * g₁)⁻¹ * g')
        rw [mul_inv_cancel_left, ← h_le_3994] at this
        exact hg' this
      obtain ⟨h, hh, eva_108⟩ := hex
      refine ⟨g * g₁ * h, fun j' hj' => ?_⟩
      rcases Finset.mem_insert.mp hj' with rfl | h_mem_889
      · rwa [h_le_3994]
      · have h2 : MvPolynomial.eval (fun a => i (ϱ (g * g₁ * h) a.1 a.2)) (∏ j ∈ S, Q j) ≠ 0 := by
          rw [h_le_1248]
          exact h_le_5182 h hh
        rw [map_prod] at h2
        exact Finset.prod_ne_zero_iff.mp h2 j' h_mem_889
  obtain ⟨integral_and_residue_independent, hgs⟩ := exists_residue_derivation_bounds Finset.univ
  obtain ⟨WF, h_le_1248⟩ := h_loc_18077 _ (exists_weighted_homogeneous_monic_relation Finset.univ)
  haveI := hG₂
  have h_le_6615 : ∃ h₀ ∈ G₂, weighted_matrix_sum_1 WF (h_cont_107 (g₀ * h₀)) ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    have := vanishing_on_finite_index_coset h_cont_107 hadj WF G₂ hidx g₀ hcon (g₀⁻¹ * integral_and_residue_independent)
    rw [mul_inv_cancel_left, ← h_le_1248, map_prod] at this
    exact Finset.prod_ne_zero_iff.mpr (fun j _ => hgs j (Finset.mem_univ j)) this
  obtain ⟨g₁, hg₁, N, M, h1, h2, h3, h4, h5, abv_100⟩ := exists_normal_subgroup_nonvanishing hc h_loc_11591 i WF G₂ g₀ hG₂ h_le_6615
  refine ⟨g₁, hg₁, N, ‖(l : ℚ_[l])‖ ^ M, h1, h2, h3, h4, by positivity, ?_, ?_⟩
  · intro g hg h_loc_18716
    apply h5 g hg
    intro P Q'
    have h_loc_19040 := induced_matrix_sub_one_bound (D := s * d) (‖(l : ℚ_[l])‖ ^ M) (by positivity) (pow_le_one₀ (norm_nonneg _) h_loc_14326)
      (ϱ g) (fun a b => (h_loc_18716 a b).le) P Q'
    have hcoe : (((h_loc_11591 g - 1) P Q' : ℤ_[l]) : ℚ_[l]) = (indexed_matrix_representation κ (s * d) ℚ_[l] (ϱ g) - 1) P Q' := by
      rw [← h_loc_10500]
      by_cases h : P = Q' <;> simp [Matrix.one_apply, h] <;> rfl
    have key : ‖((h_loc_11591 g - 1) P Q' : ℤ_[l])‖ ≤ (l : ℝ) ^ (-(M : ℤ)) := by
      rw [PadicInt.norm_def, hcoe, _root_.zpow_neg, zpow_natCast, ← inv_pow, ← Padic.norm_p]
      exact h_loc_19040
    exact Ideal.mem_span_singleton.mp ((PadicInt.norm_le_pow_iff_mem_span_pow _ M).mp key)
  · intro g hg j
    have h' : MvPolynomial.eval (fun a => i (ϱ (g₀ * g₁ * g) a.1 a.2)) (∏ j ∈ Finset.univ, Q j) ≠ 0 := by
      rw [h_le_1248]
      exact abv_100 g hg
    rw [map_prod] at h'
    exact Finset.prod_ne_zero_iff.mp h' j (Finset.mem_univ j)
end finite_scale_index.integral_polynomial_hypothesis
namespace finite_scale_index.integral_polynomial_hypothesis.B
open Matrix NumberField Module L finitary_prime_condition.MatrixAction
open multivariate_polynomial_analytic_hypothesis (Pad_200 pairing_condition_of_abs_det_le polynomial_ideal_point_set_condition Ari_100)
open E (Equ_100 embedded_point_condition complex_linear_map_of_rational analytic_matrix_condition_17)
open indexed_polynomial_row hiding PadicComplexValuation GeneralPosition_1 WeightFiltrationSplitting
open finitary_prime_condition (Val SeparatingLevelCoordinates PadicComplexValuation exists_homogeneous_polynomial_over_algebra)
open polynomial_differentiation_condition_1 (com_124)
open MvPolynomial (eval)
theorem valuation_parameter_of_field_bounds {c : ℕ} (h : PolynomialMethods.NumberFieldPolynomials_5.finite_prime_family_1 c) (h_loc_9632 : chart_index_and_discriminant_condition) : ∀ (k : Equ_100) [FiniteDimensional ℚ k] (A : Subgroup (BoundedAnalyticChart k)) (τ : BoundedAnalyticChart k) (r : ℕ),
    (∀ x ∈ A, τ * x * τ⁻¹ ∈ A) → 0 < r → NumberFieldGenerationBounds A → mem_and_fixed_by_compatible_automorphisms r (BoundedAnalyticChart k) → action_order_condition r A → ∃ (p : ℕ) (v : Pad_200 p), ∃ g ∈ A, IntegralValuations_3.val_166 v ∧ ¬ p ∣ r ∧
      v.σ = (τ * g).1 ∧ (p : ℝ) ≤ (A.index * finrank ℚ k + Real.log r + 2) ^ c := fun k _ A τ r n tendsto_inv_pow_at_top_zero ⟨k', _, o⟩ u u' => by
  have := exists_extension_matrix_data k
  obtain ⟨p, v, a, b, -, ⟨g, d, e⟩, f⟩ := h (A.map (BoundedAnalyticChart k).subtype) τ r ∅ ⟨k ⊔ k', inferInstance, fun σ m =>
    ⟨⟨σ, bounded_analytic_chart_antitone le_sup_left m⟩, o _ (bounded_analytic_chart_antitone le_sup_right m), rfl⟩⟩ (by rintro _ ⟨x, m, rfl⟩; exact ⟨_, n x m, rfl⟩) tendsto_inv_pow_at_top_zero
    fun q O σ p n v i => ⟨⟨σ, u q O σ p n v i⟩, u' q O _ p n v i, rfl⟩
  exact ⟨p, v, g, d, a, b, (eq_inv_mul_iff_mul_eq.1 e).symm, by simpa [Subgroup.index_map_subtype, (h_loc_9632 k).1] using f⟩
theorem polynomial_specialization_of_integral_hypotheses (ne : PolynomialMethods.NumberFieldPolynomials_5.matrix_norm_mul_pow_sum_bound) (mul_le_small_rpow : number_field_prime_condition) (log : polynomial_relation_condition_18) (h_loc_23459 : valuation_condition_over_number_fields_1) (D : IsHypersurfacePresentation) (l : ℕ) [Fact l.Prime] : ∃ c ≤ l ^ ((D.n + 1) ^ (D.n * (2 * D.n ^ 2)) * (D.n + 1) ^ (D.n * (2 * D.n ^ 2))),
    ∀ {C : D.LevelIndexedCoordinateFamily} {k y} (R : PrimeAnalyticFamily C k y) (i : ℚ_[l] →+* ℂ) (G G₂ : Subgroup (BoundedAnalyticChart k)), ∀ g₀ ∈ G, G ≤ K R (l ^ 2) → G₂ ≤ G →
      (∀ g ∈ G, ∀ x ∈ G₂, g * x * g⁻¹ ∈ G₂) → G₂.index ≠ 0 → ∃ g₁ ∈ G₂, ∃ N ≤ G₂, ∃ j, (∀ g ∈ G, ∀ x ∈ N, g * x * g⁻¹ ∈ N) ∧
        N.index ≤ c * G₂.index ∧ G₂ ⊓ K R (l ^ j) ≤ N ∧
        ∀ g ∈ N, ∀ ε, satisfies_hypersurface_equations D ε → ∀ τ ∈ K R (l ^ 2), integral_field_realization_norm_of_coords i ε (R.ϱ l τ) ≤ integral_field_realization_norm_of_coords i ε (R.ϱ l (g₀ * g₁ * g)) := by
  obtain ⟨s, a, -⟩ := (h_loc_23459 D).2
  choose Q bracket_quadratic_form_le definable_formula_exists_arrays eva_104 using fun ε g => ne D.n ε g
  obtain ⟨c, hc, h⟩ := prime_polynomial_degree_estimate mul_le_small_rpow (Fin D.n) l (2 * D.n ^ 2) s.card
  refine ⟨c, hc.trans (by
    rw [Fintype.card_fin]; have := (Fact.out : l.Prime).pos; have := PolynomialMethods.NumberFieldPolynomials_5.card_hypersurface_solutions_le a; gcongr <;> omega), fun {C k y} R i G G₂ g₀ m p p' nm reindex_sigma_of_admissible => ?_⟩
  have t : ∀ ε : s, ∃ g : G, ∀ τ ∈ K R (l ^ 2), integral_field_realization_norm_of_coords i ε (R.ϱ l τ) ≤ integral_field_realization_norm_of_coords i ε (R.ϱ l g) := fun ε => by
    obtain ⟨τ, u, v⟩ := exists_max_on_nonempty_of_bounded (S := K R (l ^ 2)) (fun τ => integral_field_realization_norm_of_coords i ε (R.ϱ l τ)) (fun _ => matrix_complexity_le_dimension _) ⟨1, one_mem _⟩
    obtain ⟨j, o, -, w⟩ := Subgroup.exists_pow_mem_of_index_ne_zero reindex_sigma_of_admissible τ
    exact ⟨⟨_, p' w⟩, fun τ' b => (v τ' b).trans (coordinate_bound_pow_invariant i mul_le_small_rpow log u ((a ε).1 ε.2) o).ge⟩
  choose g t using t
  have : G₂.FiniteIndex := ⟨reindex_sigma_of_admissible⟩
  obtain ⟨g₁, a1, N, e, a2, a3, -, iterate_two_pow_le_ack, e0, iterate_ack_le_higher_ack, a7⟩ := h G ((R.ϱ l).comp G.subtype) i
    (fun j => Q (s.equivFin.symm j) ((R.ϱ l (g (s.equivFin.symm j))).map i)) (G₂.subgroupOf G) ⟨g₀, m⟩ (fun g => radius_of_mem_prime_power_kernel (p g.2))
    ⟨fun x b g => nm g g.2 x b⟩ Subgroup.FiniteIndex.index_ne_zero fun j => ⟨bracket_quadratic_form_le _ _, g (s.equivFin.symm j), definable_formula_exists_arrays _ ((R.ϱ l (g (s.equivFin.symm j))).map i)⟩
  obtain ⟨j, w⟩ := exists_pow_lt_of_lt_one e0 (Padic.norm_p_lt_one (p := l))
  refine ⟨g₁, a1, N.map G.subtype, ?_, j, ?_, ?_, fun x b => ⟨⟨x, p' b.1⟩, iterate_ack_le_higher_ack _ b.1 fun u v => (radius_of_mem_prime_power_kernel b.2 u v).trans_lt w, rfl⟩, ?_⟩
  · rintro _ ⟨x, b, rfl⟩; exact a3 b
  · rintro g b _ ⟨x, b', rfl⟩; exact ⟨_, a2.1 x b' ⟨g, b⟩, rfl⟩
  · rw [Subgroup.index_map_subtype, ← Subgroup.relIndex_mul_index a3, ← Subgroup.relIndex_mul_index p', mul_assoc]
    exact Nat.mul_le_mul_right _ iterate_two_pow_le_ack
  · rintro _ ⟨x, b, rfl⟩ ε f τ u
    have := a7 x b (s.equivFin ⟨ε, (a ε).2 f⟩)
    simp only [Equiv.symm_apply_apply] at this
    exact (t ⟨ε, (a ε).2 f⟩ τ u).trans (eva_104 ε ((R.ϱ l (g ⟨ε, (a ε).2 f⟩)).map i) ((R.ϱ l (g₀ * g₁ * x)).map i) this)
end finite_scale_index.integral_polynomial_hypothesis.B
namespace finite_scale_index.integral_polynomial_hypothesis.B
open Matrix NumberField Module L finitary_prime_condition.MatrixAction
open multivariate_polynomial_analytic_hypothesis (Pad_200 pairing_condition_of_abs_det_le polynomial_ideal_point_set_condition Ari_100)
open E (Equ_100 embedded_point_condition complex_linear_map_of_rational analytic_matrix_condition_17)
open indexed_polynomial_row hiding PadicComplexValuation GeneralPosition_1 WeightFiltrationSplitting
open finitary_prime_condition (Val SeparatingLevelCoordinates PadicComplexValuation exists_homogeneous_polynomial_over_algebra)
open polynomial_differentiation_condition_1 (com_124)
variable {S : DerivationEmbeddingInvariance}
theorem prime_analytic_family_bound {valuation_filtration_piece : ℕ} (definable_vector_combination : PolynomialMethods.ContainsSpecialLinear_1 valuation_filtration_piece) {D : IsHypersurfacePresentation} (x : ∃ c ≤ valuation_filtration_piece, ∃ n ≤ valuation_filtration_piece, PolynomialMethods.NumberFieldPolynomials_5.finite_prime_family S D c n) : ∃ c ≤ PolynomialMethods.A 9 valuation_filtration_piece, ∀ {y k η} (R : PrimeAnalyticFamily (S.C D) k y) (N : ℕ) (X : ℝ), (S.C D).GeneratedFunctionAlgebra k y →
    (S.C D).arithmetic_point_condition k y η → 0 < N → finrank ℚ k + η + 2 ≤ X → N ≤ X ^ 4 → ∃ r : ℕ, 0 < r ∧ Real.log r ≤ X ^ c ∧
      ∀ j, action_order_condition r (K R (N ^ j)) := by
  obtain ⟨c, _, n, _, h⟩ := x
  refine ⟨c + 4 * (n ^ 2 + 1) + 1, by repeat' first | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero definable_vector_combination, fun {y k η} R N X a b is_compatible_lie_extension p q => ?_⟩
  obtain ⟨r, tendsto_inv_pow_at_top_zero, r1, h⟩ := h y k η a b
  have := b.1
  have t : ∀ l ∈ N.primeFactors, 0 < l * Nat.card (GL (Fin n) (ZMod l)) ∧ l * Nat.card (GL (Fin n) (ZMod l)) ≤ l ^ (n ^ 2 + 1) :=
    fun l m => by
    have := Fact.mk (Nat.prime_of_mem_primeFactors m)
    exact ⟨mul_pos this.out.pos Nat.card_pos, pow_succ' l _ ▸ Nat.mul_le_mul_left _
      (card_matrix_zmod_1 n l ▸ Nat.card_le_card_of_injective _ Units.val_injective)⟩
  have o := Finset.prod_pos fun l m => (t l m).1
  refine ⟨_, mul_pos tendsto_inv_pow_at_top_zero o, ?_, fun j q O σ u v w i => (R.ex σ).elim fun γ m => (mem_level_iff_period_congruence (pow_pos is_compatible_lie_extension j) m).2 (h _ q O σ γ (pow_pos is_compatible_lie_extension j) u
    (mt (·.mul_right _) v) (fun l f g => mt (fun d => (d.trans (Finset.dvd_prod_of_mem (a := l) (fun l => l * Nat.card (GL (Fin n) (ZMod l))) (Nat.mem_primeFactors.2
      ⟨f, f.dvd_of_dvd_pow g, is_compatible_lie_extension.ne'⟩))).mul_left _) v) w (fun a b c => i a c b) (mem_stabilizer_iff_1.1 σ.2) m)⟩
  rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
  refine abs_add_abs_le_pow_succ (le_trans (by simp; positivity) p) (r1.trans (pow_le_pow_left₀ (by positivity) p c))
    ((Real.log_le_self (by positivity)).trans (le_trans ?_ (pow_bound_of_le q _)))
  exact_mod_cast (Finset.prod_le_prod fun l m => (t l m).2).trans (by
    rw [Finset.prod_pow]; exact Nat.pow_le_pow_left (Nat.le_of_dvd is_compatible_lie_extension N.prod_primeFactors_dvd) _)
theorem exists_uniform_polynomial_exponent_1 {valuation_filtration_piece : ℕ} (definable_vector_combination : PolynomialMethods.ContainsSpecialLinear_1 valuation_filtration_piece) {a a' n n' b b' c : ℕ} (_ : a ≤ PolynomialMethods.A 9 valuation_filtration_piece) (_ : a' ≤ PolynomialMethods.A 9 valuation_filtration_piece) (_ : n ≤ PolynomialMethods.A 9 valuation_filtration_piece) (_ : n' ≤ PolynomialMethods.A 9 valuation_filtration_piece)
    (_ : b ≤ PolynomialMethods.A 9 valuation_filtration_piece) (_ : b' ≤ PolynomialMethods.A 9 valuation_filtration_piece) (_ : c ≤ valuation_filtration_piece) : ∃ e ≤ PolynomialMethods.A 29 valuation_filtration_piece, ∀ X I d N s t t' : ℝ, 2 ≤ X → 0 ≤ I → 0 ≤ d → 0 ≤ N → 0 ≤ s + (t + t') → d ≤ X ^ 1 → N ≤ X ^ 4 →
    s ≤ X ^ 1 → t ≤ X ^ b → t' ≤ X ^ b' → I ≤ a' * (a * (N ^ n * N ^ n')) → (I * d + (s + (t + t')) + 2) ^ c ≤ X ^ e :=
  ⟨_, by repeat' first | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero definable_vector_combination, fun _ _ _ _ _ _ _ x _ _ _ _ d N s t t' I => pow_bound_of_le (abs_add_abs_le_pow_succ x (abs_add_abs_le_pow_succ x (mul_le_pow_add_of_le x (I.trans (mul_le_pow_add_of_le x (nat_cast_le_self_indexed_pow x a') (mul_le_pow_add_of_le x (nat_cast_le_self_indexed_pow x a)
    (mul_le_pow_add_of_le x (pow_bound_of_le N n) (pow_bound_of_le N n'))))) d) (abs_add_abs_le_pow_succ x s (abs_add_abs_le_pow_succ x t t'))) (x.trans_eq (pow_one _).symm)) c⟩
theorem valuation_comparison_of_presentations {valuation_filtration_piece : ℕ} (definable_vector_combination : PolynomialMethods.ContainsSpecialLinear_1 valuation_filtration_piece) (differential_span_of_derivation_stability : ∃ c ≤ valuation_filtration_piece, PolynomialMethods.NumberFieldPolynomials_5.finite_prime_family_1 c) (h_loc_9632 : chart_index_and_discriminant_condition) (ne : PolynomialMethods.NumberFieldPolynomials_5.matrix_norm_mul_pow_sum_bound) (mul_le_small_rpow : number_field_prime_condition) (log : polynomial_relation_condition_18) (h_loc_23459 : valuation_condition_over_number_fields_1) {D D' : IsHypersurfacePresentation}
    (hn : D.n ≤ valuation_filtration_piece) (hn' : D'.n ≤ valuation_filtration_piece) (s : ∃ c ≤ valuation_filtration_piece, ∃ n ≤ valuation_filtration_piece, PolynomialMethods.NumberFieldPolynomials_5.finite_prime_family S D c n) (s' : ∃ c ≤ valuation_filtration_piece, ∃ n ≤ valuation_filtration_piece, PolynomialMethods.NumberFieldPolynomials_5.finite_prime_family S D' c n) :
    ∃ c ≤ PolynomialMethods.A 29 valuation_filtration_piece, PolynomialMethods.NumberFieldPolynomials_5.prime_index_family S D D' c := by
  obtain ⟨a, ha, st⟩ := polynomial_specialization_of_integral_hypotheses ne mul_le_small_rpow log h_loc_23459 D 3
  obtain ⟨a', ha', st'⟩ := polynomial_specialization_of_integral_hypotheses ne mul_le_small_rpow log h_loc_23459 D' 3
  obtain ⟨b, hb, matrix_map_mul_1⟩ := prime_analytic_family_bound definable_vector_combination s
  obtain ⟨b', hb', h_arg_4105⟩ := prime_analytic_family_bound definable_vector_combination s'
  obtain ⟨c, hc, pl⟩ := differential_span_of_derivation_stability
  replace pl := valuation_parameter_of_field_bounds pl h_loc_9632
  obtain ⟨e, he, h⟩ := exists_uniform_polynomial_exponent_1 definable_vector_combination (n := D.n ^ 2) (n' := D'.n ^ 2) (ha.trans (by repeat' first | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero definable_vector_combination)) (ha'.trans (by repeat' first | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero definable_vector_combination)) (by repeat' first | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero definable_vector_combination) (by repeat' first | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero definable_vector_combination) hb hb' hc
  refine ⟨e, he, fun y y' k η R R' i N r g₀ h1 h2 h3 h4 is_compatible_lie_extension tendsto_inv_pow_at_top_zero u m m' => ?_⟩
  have := h1.2.1
  have eta_pos := h2.1
  have analytic_at_of_local_condition := Real.log_natCast_nonneg r
  have n1 : (1 : ℝ) ≤ N := by exact_mod_cast is_compatible_lie_extension
  have d0 : (0 : ℝ) ≤ finrank ℚ k := by positivity
  have M0 : 0 < 3 ^ 2 * N := by positivity
  generalize hX : finrank ℚ k + η + N + Real.log r + 2 = X
  have cubic_parameter_bound : 3 ≤ X := by linarith
  have eight_mul_sq_le_add_three_cube : ((3 ^ 2 * N : ℕ) : ℝ) ≤ X ^ 4 := by
    push_cast; exact mul_le_pow_add_of_le (e := 2) (f := 2) (by linarith) (by nlinarith) (by nlinarith)
  obtain ⟨t, t0, t1, t2⟩ := matrix_map_mul_1 R _ X h1 h2 M0 (by linarith) eight_mul_sq_le_add_three_cube
  obtain ⟨t', matrix_submodule_bound_combined, integral_base_of_positive_level, valuation_of_lie_reduction_1⟩ := h_arg_4105 R' _ X h3 h4 M0 (by linarith) eight_mul_sq_le_add_three_cube
  have le : K R (3 ^ 2 * N) ⊓ K R' (3 ^ 2 * N) ≤ K R (3 ^ 2) ⊓ K R' (3 ^ 2) := inf_le_inf (filtration_mono (dvd_mul_right _ _)) (filtration_mono (dvd_mul_right _ _))
  have op := fun j => (generation_bounds_of_level_pos R (pow_pos M0 j)).log_quadratic_bound (generation_bounds_of_level_pos R' (pow_pos M0 j))
  have exists_continuous_polynomial_divided_difference : ∀ j j', j ≤ j' → 3 ^ j ∣ (3 ^ 2 * N) ^ j' := fun j j' f => pow_dvd_pow_of_dvd_of_le ((dvd_pow_self 3 two_ne_zero).mul_right N) f
  obtain ⟨g₁, a1, A, a2, j, a3, le_one_sub_inv_mul, iterate_two_pow_le_ack, iterate_ack_le_higher_ack⟩ := st R i _ _ g₀ (show g₀ ∈ K R (3 ^ 2) ⊓ K R' (3 ^ 2) from ⟨m, m'⟩) inf_le_left le
    (fun g _ x b => Subgroup.Normal.conj_mem inferInstance x b g) (Subgroup.index_inf_ne_zero (congruence_index_ne_zero_and_le R M0).1 (congruence_index_ne_zero_and_le R' M0).1)
  have s1 : ∀ j', K R ((3 ^ 2 * N) ^ (j + j' + 1)) ⊓ K R' ((3 ^ 2 * N) ^ (j + j' + 1)) ≤ A := fun j' => le_trans (le_inf (inf_le_inf
    (filtration_mono (dvd_pow_self _ (by omega))) (filtration_mono (dvd_pow_self _ (by omega)))) (inf_le_left.trans (filtration_mono (exists_continuous_polynomial_divided_difference _ _ (by omega))))) iterate_two_pow_le_ack
  have m1 := mul_mem (show g₀ ∈ K R (3 ^ 2) ⊓ K R' (3 ^ 2) from ⟨m, m'⟩) (le a1)
  obtain ⟨g₂, evr_100, B, blm_100, j', def_100, par_102, auxiliary_height_bound, polynomial_matrix_data_1⟩ := st' R' i _ A _ m1 inf_le_right (a2.trans le) a3 (((op _).mono (s1 0)).exists_common_coordinate_indexing h_loc_9632)
  have s2 := (le_inf (s1 j') (inf_le_right.trans (filtration_mono (exists_continuous_polynomial_divided_difference j' _ (by omega))))).trans auxiliary_height_bound
  obtain ⟨p, v, g, c1, c2, curve_point_vanishing_of_fiber_hypotheses, integer_ring_criterion_of_saturation, curve_point_bound_of_auxiliary_bounds⟩ := pl k B (g₀ * g₁ * g₂) (r * (t * t')) (def_100 _ (mul_mem m1 (le (a2 evr_100)))) (by positivity)
    ((op _).mono s2) (valuation_parameter_of_dvd u (dvd_mul_right _ _)) fun q O σ a b c d => s2 ⟨t2 _ q O σ a (mt (fun f => (f.mul_right _).mul_left _) b) c d,
      valuation_of_lie_reduction_1 _ q O σ a (mt (fun f => (f.mul_left _).mul_left _) b) c d⟩
  have dot_product_singleton_words := mul_mem evr_100 (blm_100 c1)
  have ad_cube_apply_eq_ad_apply := mul_mem m1 (le (a2 dot_product_singleton_words))
  have number_field_polynomial_data_2 : g₀⁻¹ * (g₀ * g₁ * g₂ * g) ∈ K R (3 ^ 2 * N) ⊓ K R' (3 ^ 2 * N) := by simpa only [mul_assoc, inv_mul_cancel_left] using mul_mem a1 (a2 dot_product_singleton_words)
  rw [← mul_assoc] at ad_cube_apply_eq_ad_apply
  refine ⟨p, v, _, c2, integer_ring_criterion_of_saturation, mt (·.mul_right _) curve_point_vanishing_of_fiber_hypotheses, ⟨ad_cube_apply_eq_ad_apply.1, mul_assoc _ g₂ g ▸ iterate_ack_le_higher_ack _ dot_product_singleton_words⟩, ⟨ad_cube_apply_eq_ad_apply.2, polynomial_matrix_data_1 g c1⟩,
    period_growth_iff_inv_mul_mem.2 (filtration_mono (dvd_mul_left _ _) number_field_polynomial_data_2.1), period_growth_iff_inv_mul_mem.2 (filtration_mono (dvd_mul_left _ _) number_field_polynomial_data_2.2), curve_point_bound_of_auxiliary_bounds.trans ?_⟩
  rw [Nat.cast_mul, Nat.cast_mul, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
  refine h X _ _ _ _ _ _ (by linarith) (by positivity) d0 (by positivity) (by positivity) (by linarith) eight_mul_sq_le_add_three_cube (by linarith) t1 integral_base_of_positive_level ?_
  exact_mod_cast par_102.trans (Nat.mul_le_mul_left _ (le_one_sub_inv_mul.trans (Nat.mul_le_mul_left _
    (Subgroup.index_inf_le.trans (Nat.mul_le_mul (congruence_index_ne_zero_and_le R M0).2 (congruence_index_ne_zero_and_le R' M0).2)))))
end finite_scale_index.integral_polynomial_hypothesis.B
namespace finite_scale_index.integral_polynomial_hypothesis.B
open Matrix NumberField Module L finitary_prime_condition.MatrixAction
open multivariate_polynomial_analytic_hypothesis (Pad_200 pairing_condition_of_abs_det_le polynomial_ideal_point_set_condition Ari_100)
open E (Equ_100 embedded_point_condition complex_linear_map_of_rational analytic_matrix_condition_17)
open indexed_polynomial_row hiding PadicComplexValuation GeneralPosition_1 WeightFiltrationSplitting
open finitary_prime_condition (Val SeparatingLevelCoordinates PadicComplexValuation exists_homogeneous_polynomial_over_algebra)
open polynomial_differentiation_condition_1 (com_124)
open Filter Topology
variable {S : DerivationEmbeddingInvariance}
theorem polynomial_lift_of_minpoly {valuation_filtration_piece : ℕ} (definable_vector_combination : PolynomialMethods.ContainsSpecialLinear_1 valuation_filtration_piece) (lie_normalizer_reduction_1 : F.lie_normalizer_reduction_2) (homogeneous_relation_matrix : intermediate_field_condition_10) (mul_le_small_rpow : number_field_prime_condition) (log : polynomial_relation_condition_18) (h_loc_23459 : valuation_condition_over_number_fields_1) (adjoint_transform_sub_valuation_le : frobenius_intertwining_matrix_criterion) (uniform_bounds_of_certificates : algebraic_ratio_approximation) (prime_ideal_matrix_lift : bounded_product_of_adjoint_comparison)
    (h_loc_12126 : Ext S → number_field_valuation_bound_9 S) (x : Ext S) (rk : number_field_valuation_condition_65 S) {D U₀} (s : Top.hypersurface_root_condition D U₀) {r₀ : ℕ} [Fact r₀.Prime] (r2 : 2 < r₀)
    (exi_138 : ∀ y ∈ D.X, y ∈ derivation_residue_set U₀ → MatrixReduction.WeightedIrreducibilityBounds D r₀ y) {c c' ζ} (_ : c' ≤ valuation_filtration_piece) (transcendence_basis_specialization_step : PolynomialMethods.NumberFieldPolynomials_5.complex_height_condition S D r₀ c c' ζ) (g_of_lefschetz_and_symmetric_operators : ∃ c ≤ valuation_filtration_piece, PolynomialMethods.NumberFieldPolynomials_5.analytic_number_field_condition_at S D c)
    (id : ∃ c ≤ valuation_filtration_piece, PolynomialMethods.NumberFieldPolynomials_5.presentation_valuation_specialization D c) : ∃ c ≤ PolynomialMethods.A 12 valuation_filtration_piece, PolynomialMethods.NumberFieldPolynomials_5.finite_prime_data S D U₀ c r₀ ζ := by
  obtain ⟨c0, az, transcendence_basis_specialization_step⟩ := transcendence_basis_specialization_step
  obtain ⟨c₁, _, g_of_lefschetz_and_symmetric_operators⟩ := g_of_lefschetz_and_symmetric_operators
  obtain ⟨c₂, _, id⟩ := id
  refine ⟨c₁ + (c' + 3).factorial + 1 + (c' + c' + 1 + 1 + 1) * c₂, by repeat' first | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero definable_vector_combination, by omega, az, fun y hy k η R hi hh hz => ?_⟩
  obtain ⟨r, tendsto_inv_pow_at_top_zero, r1, g_of_lefschetz_and_symmetric_operators⟩ := g_of_lefschetz_and_symmetric_operators y k η hi hh
  have deformed_anticommutator : (2 : ℝ) ≤ finrank ℚ k + η + 2 := by have := hh.1; simp; positivity
  refine ⟨r * (c' + 3).factorial, by positivity, ?_, fun p w σ i blm_100 par_102 def_100 m top => ?_⟩
  · rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
    exact (abs_add_abs_le_pow_succ deformed_anticommutator r1 ((Real.log_le_self (by positivity)).trans (nat_cast_le_self_indexed_pow deformed_anticommutator _))).trans (pow_le_pow_right₀ (by linarith) (Nat.le_add_right _ _))
  have projection_eq_of_bracket_eq_zero := lt_prime_of_factorial_dvd w def_100 (dvd_mul_left _ _)
  obtain ⟨γ, mk⟩ := R.ex σ
  obtain ⟨E, f, z, ω, 𝔱, δ₀, δ, transcendence_basis_specialization_step, -, ce, -⟩ := transcendence_basis_specialization_step p w y γ blm_100 (exi_138 y hi.1 hy) ((mem_level_iff_period_congruence (R := R) (by omega) mk).1 m) (by omega)
    (par_102 ▸ mem_stabilizer_iff_1.1 σ.2 _ hz) (g_of_lefschetz_and_symmetric_operators p w (mt (·.mul_right _) def_100) (par_102 ▸ mem_stabilizer_iff_1.1 σ.2)) (par_102 ▸ mk)
  obtain ⟨θ, e1, e2, spe_100, ⟨N, n1, j, power_growth_estimate_of_le_pow⟩, N', polynomial_bound_by_sixth_power, eight_mul_sq_le_add_three_cube, mixed_sum_le_cube⟩ := ce x.ar.1
  obtain ⟨pair_eq_code_of_equality, -, d1, d2, ⟨_, -, d3⟩, -⟩ := transcendence_basis_specialization_step.frob
  have finite_of_separating_valuations : exists_positive_trace_ratio δ *ᵥ z = z := mul_vec_mem_of_generators (W := (exists_positive_trace_ratio δ).mulVecLin.eqLocus .id).2 (fun a h => (lifted_matrix_mul_vec δ a).trans (congrArg cartier_operator_of_perfect_field (d2 a h))) transcendence_basis_specialization_step.tor.1.2.2
  obtain ⟨sep, d, d0, dl, id⟩ := id z transcendence_basis_specialization_step.tor.1.1 θ N N' (p ^ j) spe_100.1 (Algebra.commute_of_mem_adjoin_singleton_of_commute
    (mul_vec_mem_of_mem_adjoin (Rat.castHom ℝ) e1) ((map_ad_intertwining (Rat.castHom ℝ) d1.1 z).trans (congrArg (ad D.L ℝ · * _) finite_of_separating_valuations)).symm).eq.symm
    (fun ω h => (Algebra.commute_of_mem_adjoin_singleton_of_commute e1 ((h_loc_23459 D).1 𝔱 δ (Submodule.ext fun b =>
      mem_matrix_centralizer_iff.trans (transcendence_basis_specialization_step.tor.2.1 b).symm) ⟨(isUnit_iff_isUnit_det _).2 d3.2.1.isUnit, d1.1⟩ d2 ω h).symm).eq.symm) power_growth_estimate_of_le_pow eight_mul_sq_le_add_three_cube mixed_sum_le_cube
  have t := adjoint_transform_sub_valuation_le D _ k y R _ p w r₀ γ c E f z ω 𝔱 δ₀ δ (by omega) mk transcendence_basis_specialization_step
  obtain ⟨W', -, invariant_period_coefficient, h_le_6298, exponent_table, -⟩ := t 3 (by omega)
  refine ⟨d, (dl.trans ?_).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_left _ _)), d0, fun l _ v a o eta_100 => ?_⟩
  · have p2 : (2 : ℝ) ≤ p := by exact_mod_cast (by omega : 2 ≤ p)
    exact_mod_cast pow_bound_of_le (abs_add_abs_le_pow_succ p2 (abs_add_abs_le_pow_succ p2 (show (N : ℝ) ≤ p ^ c' by exact_mod_cast n1) (show (N' : ℝ) ≤ p ^ c' by exact_mod_cast polynomial_bound_by_sixth_power))
      (p2.trans_eq (pow_one _).symm)) c₂
  obtain ⟨W, -, tez_100, twm_100, analytic_tensor_entry, -⟩ := t l o
  have u := tez_100.1.1.map v.κ.mapMatrix
  obtain ⟨A, a1, a2⟩ : ∃ A ∈ Algebra.adjoin ℂ {com_124 θ}, SemiconjBy (W.map v.κ) A (ad D.L ℂ (v.κ ∘ a)) := by
    obtain ⟨a, q, -, h_loc_2805, rfl⟩ := exists_scaled_power_log log eta_100 (mul_pos c0 pair_eq_code_of_equality)
    rw [← map_matrix_ad, ad_smul_of_comm_ring]
    refine semiconj_lift_adjoin ?_ _ (mul_vec_mem_of_mem_adjoin v.κ (Subalgebra.smul_mem _ ((log _ _ l _ ⟨_, D.mem⟩ (mem_level_three_of_related R l _)).2 a h_loc_2805).1 q))
    rintro _ rfl
    refine ⟨com_124 δ ^ f, pow_mem (mul_vec_mem_of_mem_adjoin (Rat.castHom ℂ) e2) f, ?_⟩
    rw [← complex_linear_map_eq_complexification v.κ, ← Matrix.map_pow, map_pow]
    exact SemiconjBy.map analytic_tensor_entry v.κ.mapMatrix
  refine ⟨fun π m e => ?_, fun U ex => prime_ideal_matrix_lift D U y _ (uniform_bounds_of_certificates D U y ex.1).1 (mem_extended_span_iff.2 (Submodule.span_mono (Set.image_mono (commutator_stable_iff_exists_lie_element lie_normalizer_reduction_1 ex.1 ex.2.1))
    (mem_extended_span_iff.1 (mem_normalizer_iff_1.2 (mul_vec_mem_of_mem_adjoin_1 (completion_limit_of_lie_relations (valuation_matrix_aeval R mk) (x.transcendence_basis_specialization_step.2.2.2.2.1 D σ y γ _ mk (small_range_sequence_of_det hi.1)) v.κ) (map_matrix_ad v.κ a ▸ mul_vec_mem_of_mem_adjoin v.κ
      ((log _ _ l _ ⟨_, D.mem⟩ (mem_level_three_of_related R l σ)).2 a eta_100).1)))))) (separable_minpoly_of_unit_semiconj (sep.map (f := Rat.castHom ℂ)) ((aeval_matrix_map (Rat.castHom ℂ) θ _).symm.trans
        (by rw [minpoly.aeval]; simp)) a1 u a2) fun ε e b q => (padic_retract_of_log_bound homogeneous_relation_matrix log h_loc_23459 v e (fun τ => h_loc_12126 x D U₀ s y hy k η R i σ hi hh top l v ε τ e)
          (rk D y k U hi ex l) eta_100 b q).trans ?_⟩
  · obtain ⟨π', m', e'⟩ := semiconj_lift_adjoin (W := W.map v.κ) (𝒜 := hypersurface_bound_of_jacobian D (com_124 θ)) (by
      rintro _ (rfl | ⟨ω, h, rfl⟩)
      exacts [⟨A, Algebra.adjoin_mono (by simp) a1, a2⟩, ⟨_, Algebra.subset_adjoin (.inr ⟨ω, h, rfl⟩), (complexification_commutes_with_image v.κ twm_100 ω h).symm⟩]) π m
    have := (SeparatingLevelCoordinates.mul (A := W.map v.κ) (fun a b => (v.nm _).trans_le (tez_100.2.1 a b)) (id v.toVal (by
      rw [← map_natCast v.κ, v.nm]; exact Padic.norm_natCast_eq_one_iff.2 (((Nat.coprime_primes Fact.out w.hp.1).2 o).pow_right j)) π' m'
      (u.mul_left_cancel ((e'.mul_right e').eq.trans (by rw [e]; exact e'.eq.symm)))) one_pos.le one_pos.le).mul (B := W⁻¹.map v.κ)
      (fun a b => (v.nm _).trans_le (tez_100.2.2 a b)) (by positivity) one_pos.le
    rwa [mul_one, mul_one, mul_smul_comm, e'.eq, smul_mul_assoc, mul_assoc, ← Matrix.map_mul,
      mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 tez_100.1.1), Matrix.map_one _ (map_zero _) (map_one _), mul_one] at this
  obtain ⟨m, o, -, h⟩ := Subgroup.exists_pow_mem_of_index_ne_zero (congruence_index_ne_zero_and_le R (pow_pos (Fact.out : l.Prime).pos 2)).1 (σ ^ (c * f))
  have o' := mul_pos (mul_pos c0 pair_eq_code_of_equality) o
  rw [← pow_mul] at h
  rw [← coordinate_bound_pow_invariant i mul_le_small_rpow log (show σ ∈ K R (3 ^ 2) from top.1) e o', coordinate_bound_of_automorphism_pow i h_loc_23459 invariant_period_coefficient h_le_6298 exponent_table e, ← coordinate_bound_of_automorphism_pow v.κ h_loc_23459 tez_100 twm_100 analytic_tensor_entry e]
  obtain ⟨a', q, q0, h_loc_2805, e'⟩ := exists_scaled_power_log log eta_100 o'
  refine projected_matrix_complexity_le D.mem (map_matrix_ad v.κ a ▸ mul_vec_mem_of_mem_adjoin v.κ (Algebra.adjoin_le ?_ (representation_mem_adjoin_ad log h h_loc_2805))) (map_ad_intertwining _ (mem_level_three_of_related R l _).1.2)
    ((mem_level_three_of_related R l _).1.1.map v.κ.mapMatrix) e.1 (e.2.1 _)
  rintro _ rfl
  rw [← (inv_smul_eq_iff₀ q0).2 e', ad_smul_of_comm_ring]
  exact Subalgebra.smul_mem _ (Algebra.self_mem_adjoin_singleton _ _) _
end finite_scale_index.integral_polynomial_hypothesis.B
