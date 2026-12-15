import P.EvConst_M51340
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace AlgebraicCoordinates_1.admissible_local_sections.U
open MvPolynomial Matrix
open Filter hiding map map_map map_id map_one map_mul map_add map_zero map_injective map_neg map_inv map_div map_smul
open E291425 (base_field GeneratedDegreeBound CommonFormallyEtaleHypersurfaceChart)
open AlgebraicCoordinates_1.MarkedFrame (GeneratedFunctionAlgebra filtered_span_condition TorusCoordinateRealization)
open scoped Classical
open E291425 (finrank_adjoin_le_card_of_galois_labels Place_1)
set_option maxHeartbeats 800000 in
theorem integral_polynomial_criterion_10 : number_field_elimination_condition_5 := fun homogeneous_descent_of_ratio_generation δ S f hf u => by
  have st := con_101 S hf
  have weighted_polynomial_degree := hypersurface_adjoint_relation S homogeneous_descent_of_ratio_generation hf u
  choose θ hθ using fun j => exists_aeval_compatible_specialization (germ_hom S j) fun A d a z => S.eq_iff_eventually_eq_representatives.2 (((Germ.coe_eq.1 z).and (weighted_polynomial_degree j d)).mono fun n x =>
    (x.2 _ (S.homogeneous_of_iterated_operator a n) x.1).trans (by rw [UltrafilterSpecialization.smooth_mollifier_commutator_deriv_bound, map_zero, derivation_series_zero]))
  have hq : ∀ j A B d, A.IsHomogeneous d → B.IsHomogeneous d → θ j (exists_fraction_of_adjoin_eq A B) = RatFunc.C (exists_congruent_lift_of_small_coordinates Φ (ev S j A / ev S j B)) :=
    fun j A B d a b => (hθ j A B d a b).trans (congrArg _ (Germ.coe_div _ _).symm)
  have hc : ∀ j c, θ j (algebraMap S.extended_coordinate_values _ c) = RatFunc.C (exists_congruent_lift_of_small_coordinates Φ fun n => algebraMap base_field Φ (exists_finite_level_representatives (c : Q) n)) := fun j c => by
    rw [power_series_lift_C, hθ j _ _ 0 (isHomogeneous_C _ _) (isHomogeneous_one _ _), map_one, div_one]; exact congrArg _ (ev_const S j c)
  obtain ⟨O, hO⟩ : ∃ O : IntermediateField S.extended_coordinate_values (DifferentialGeneratingSystem S.extended_coordinate_values), ∀ a, a ∈ O ↔ a ∈ local_pair_relation S.extended_coordinate_values ∧
      ∀ j, ∃ w ∈ analytic_bound_of_arithmetic_data fun n => S.m n j, RatFunc.C w = θ j a :=
    ⟨local_pair_relation _ ⊓ (⨅ j, ((analytic_bound_of_arithmetic_data fun n => S.m n j).map RatFunc.C).comap (θ j)).toIntermediateField fun c => Subfield.mem_iInf.2
      fun j => ⟨_, lift_iff_eventually_dominates_rank.2 fun _ => .of_forall fun n => by rw [base_scalar_height_eq_zero]; exact Nat.zero_le _, (hc j c).symm⟩,
      fun a => IntermediateField.mem_inf.trans (and_congr_right' Subfield.mem_iInf)⟩
  have exi_145 : ∀ {a j} {w : ℕ → Φ}, a ∈ O → θ j a = RatFunc.C (exists_congruent_lift_of_small_coordinates Φ w) → ∀ c, ∀ᶠ n in root_coroot_span, c * finrank_adjoin_le_card_of_galois_labels base_field (w n) ≤ S.m n j :=
    fun {a j w} m e => let ⟨_, x, y⟩ := ((hO a).1 m).2 j; lift_iff_eventually_dominates_rank.1 (RatFunc.C_injective (y.trans e) ▸ x)
  obtain ⟨ρ, hρ⟩ : ∃ ρ : DifferentialGeneratingSystem S.extended_coordinate_values →+* DifferentialGeneratingSystem S.extended_coordinate_values, ∀ A B, ρ (exists_fraction_of_adjoin_eq A B) = exists_fraction_of_adjoin_eq (f.pull A) (f.pull B) :=
    ⟨IsFractionRing.lift (g := (algebraMap _ _).comp f.pull.toRingHom) ((IsFractionRing.injective _ _).comp f.pull_injective),
      fun A B => by rw [exists_fraction_of_adjoin_eq, map_div₀, IsFractionRing.lift_algebraMap, IsFractionRing.lift_algebraMap]; rfl⟩
  haveI : Nonempty (Φ →ₐ[base_field] Φ) := ⟨.id _ _⟩
  choose φ hφ using fun j => ((st j).mono fun n h => star (relation_witness_row S n j) h.1).choice
  have x1 := isHomogeneous_X (σ := Fin 3) S.extended_coordinate_values
  have residue_coordinate_1 : ∀ j, ∀ᶠ n in root_coroot_span, ∀ i, ev S j (X i) n = aeval hom_200 (S.ι n j i) := fun j => eventually_all.2 fun i =>
    (S.eventually_specialize_variable i).mono fun n h => by rw [ev, h, bind₁_X_right]
  have key : ∀ j, ∀ a ∈ local_pair_relation S.extended_coordinate_values, ρ a ∈ local_pair_relation S.extended_coordinate_values ∧ ∃ w : ℕ → Φ, θ (j + 1) a = RatFunc.C (exists_congruent_lift_of_small_coordinates Φ w) ∧
      θ j (ρ a) = RatFunc.C (exists_congruent_lift_of_small_coordinates Φ fun n => φ j n (w n)) := fun j a m => by
    induction m using IntermediateField.adjoin_induction with
    | mem _ h =>
      obtain ⟨⟨i, l⟩, rfl⟩ := h
      rw [hρ, f.pull_variable, f.pull_variable]
      refine ⟨homogeneous_fraction_mem_local_relation (f.hom i) (f.hom l), _, hq _ _ _ 1 (x1 i) (x1 l), (hq _ _ _ _ (f.hom i) (f.hom l)).trans
        (congrArg _ (Germ.coe_eq.2 ?_))⟩
      filter_upwards [residue_coordinate_1 (j + 1), hφ j, st j] with n a ⟨_, c, c0, b⟩ ⟨_, _, _, c', c1, k⟩
      have h := (S.thi_100 n (j + 1)).hom.1
      rw [Pi.div_apply, Pi.div_apply, a, a, map_div₀, b _ _ (h i), b _ _ (h l), k, k, mul_div_mul_left _ _ (pow_ne_zero _ c0),
        map_mul, map_mul, mul_div_mul_left _ _ (by simpa using c1)]
      rfl
    | algebraMap c =>
      have : ρ (algebraMap S.extended_coordinate_values _ c) = algebraMap S.extended_coordinate_values _ c := by
        rw [power_series_lift_C, hρ, map_one]; exact congrArg (exists_fraction_of_adjoin_eq · 1) (f.pull.commutes c)
      rw [this]
      exact ⟨algebraMap_mem _ c, _, hc _ c, (hc j c).trans (by simp only [AlgHom.commutes])⟩
    | add a b _ _ x y =>
      obtain ⟨x, w, p, q⟩ := x
      obtain ⟨y, w', p', q'⟩ := y
      rw [ρ.map_add, RingHom.map_add, RingHom.map_add, p, p', q, q', ← RingHom.map_add RatFunc.C, ← RingHom.map_add RatFunc.C,
        ← (exists_congruent_lift_of_small_coordinates Φ).map_add, ← (exists_congruent_lift_of_small_coordinates Φ).map_add]
      exact ⟨add_mem x y, _, rfl, congrArg _ (congrArg _ (funext fun n => (map_add (φ j n) _ _).symm))⟩
    | mul a b _ _ x y =>
      obtain ⟨x, w, p, q⟩ := x
      obtain ⟨y, w', p', q'⟩ := y
      rw [ρ.map_mul, RingHom.map_mul, RingHom.map_mul, p, p', q, q', ← RingHom.map_mul RatFunc.C, ← RingHom.map_mul RatFunc.C,
        ← (exists_congruent_lift_of_small_coordinates Φ).map_mul, ← (exists_congruent_lift_of_small_coordinates Φ).map_mul]
      exact ⟨mul_mem x y, _, rfl, congrArg _ (congrArg _ (funext fun n => (map_mul (φ j n) _ _).symm))⟩
    | inv a _ x =>
      obtain ⟨x, w, p, q⟩ := x
      rw [map_inv₀ ρ, map_inv₀, map_inv₀, p, q]
      exact ⟨inv_mem x, w⁻¹, (map_inv₀ _ _).symm.trans (congrArg _ (Germ.coe_inv w).symm), (map_inv₀ _ _).symm.trans
        (congrArg _ ((Germ.coe_inv _).symm.trans (congrArg (exists_congruent_lift_of_small_coordinates Φ) (funext fun n => (map_inv₀ (φ j n) _).symm))))⟩
  refine ⟨O, lt_of_le_not_ge (fun a m => ((hO a).1 m).1) fun l => ?_, fun a m al => (hO a).2 ⟨m, fun j => ?_⟩,
    fun A B m => ?_, fun r d A h s li i => (hO _).2 ⟨homogeneous_fraction_mem_local_relation (h i).2.2 (h 0).2.2, fun j =>
      ⟨_, lift_iff_eventually_dominates_rank.2 fun c => ?_, (hq j _ _ d (h i).2.2 (h 0).2.2).symm⟩⟩⟩
  · obtain ⟨n, a, b, c⟩ := ((residue_coordinate_1 0).and ((weighted_polynomial_degree 0 1).and (eventually_all.2 fun i =>
      exi_145 (l (homogeneous_fraction_mem_local_relation (x1 i) (x1 0))) (hq 0 _ _ 1 (x1 i) (x1 0)) 4))).exists
    have := (height_homogeneous_scaling (S.thi_100 n 0).hom.1 (S.thi_100 n 0).nz).ge.trans (E291425.height_le_sum_ratio_degrees _ (j := 0) fun z => X_ne_zero 0
      (b _ (isHomogeneous_X _ 0) (by rwa [bind₁_X_right])))
    simp only [Pi.div_apply, a] at c
    rw [Fin.sum_univ_three] at this
    have p := le_mul_of_one_le_right (Nat.cast_nonneg (S.m n 0)) (show 1 ≤ E291425.ht base_field hom_200 from homogeneous_height_pos)
    have := c 0; have := c 1; have := c 2; have := (S.thi_100 n 0).localized_indicator_weight_sub_eq
    omega
  · obtain ⟨p, pm, e⟩ := al.isIntegral
    obtain ⟨-, w, a1, -⟩ := key (j - 1) a m
    rw [sub_add_cancel] at a1
    choose v v1 v2 using fun i : Fin (p.natDegree + 1) => ((hO _).1 (p.coeff i).2).2 j
    refine ⟨_, root_mem_of_monic v1 (RatFunc.C_injective (by
      rw [v2, Fin.val_last, pm.coeff_natDegree, RingHom.map_one]; exact (θ j).map_one))
      (RatFunc.C_injective ?_), a1.symm⟩
    have e := (Polynomial.hom_eval₂ p _ (θ j) a).symm.trans ((congrArg (θ j) e).trans (θ j).map_zero)
    rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range] at e
    rw [map_sum, RingHom.map_zero, ← e]
    exact Finset.sum_congr rfl fun i _ => by rw [RingHom.map_mul, RingHom.map_pow, v2, a1]; rfl
  · rw [← hρ]
    refine (hO _).2 ⟨(key 0 _ ((hO _).1 m).1).1, fun j => ?_⟩
    obtain ⟨-, w, a1, a2⟩ := key j _ ((hO _).1 m).1
    refine ⟨_, lift_iff_eventually_dominates_rank.2 fun c => ?_, a2.symm⟩
    filter_upwards [exi_145 m a1 (c * δ), hφ j, st j] with n x ⟨y, _⟩ ⟨_, _, z, _⟩
    rw [y]
    exact Nat.le_of_mul_le_mul_left (c := δ) (by nlinarith [Nat.mul_le_mul_left (zpow_mul_mem_padic_int_iff S n j) x]) (two_pos.trans_le S.two)
  · obtain ⟨K, bounded_rename_monomial_mul_var⟩ := linear_independent_evaluated_family r (Nat.pos_of_ne_zero (by rintro rfl; exact (h 0).2.1 (by simpa using s)))
    choose T t1 t2 using fun i => (h i).1 j ((r + 1) * (2 * (c * K)))
    have z : ∀ i, ∀ᶠ n in root_coroot_span, ∀ a : scaled_corrections_mem_valuation_subring, eval a.rep (bind₁ (S.ι n j) (S.smooth_mollifier_commutator_deriv_bound n (A i))) = 0 → a ∈ T i n := fun i => map_eval_two_eq_projection fun x => by
      by_cases e : aeval (S.p j (x : Germ root_coroot_span scaled_corrections_mem_valuation_subring)) (A i) = 0
      · exact ((t2 i _ e).and (germ_representative_eventually_eq x)).mono fun n y _ => (congrArg (· ∈ T i n) y.2).mp y.1
      · exact ((eventually_not_of_not_eventually (mt (dependent_pair_germ_bound S).2 e)).and (germ_representative_eventually_eq x)).mono fun n y w =>
          (y.1 (by rwa [show PadicComplexValuation.at (x : Germ root_coroot_span scaled_corrections_mem_valuation_subring) n = x n from y.2])).elim
    have s0 : exists_congruent_lift_of_small_coordinates Φ (∑ i, ev S j (A i)) = exists_congruent_lift_of_small_coordinates Φ 0 := by
      rw [map_sum, map_zero]; exact (map_sum (germ_hom S j) A _).symm.trans (by rw [s, map_zero])
    filter_upwards [eventually_all.2 t1, eventually_all.2 z, Germ.coe_eq.1 s0, exists_independent_polynomial_family S li, weighted_polynomial_degree j d,
      exi_138 S hf u j (2 * (c * K))] with n a b e l k w
    have := bounded_rename_monomial_mul_var (fun i => bind₁ (S.ι n j) (S.smooth_mollifier_commutator_deriv_bound n (A i))) _ (Finset.univ.biUnion fun i => T i n)
      (fun i => (S.homogeneous_of_iterated_operator (h i).2.2 n).aeval _ (S.thi_100 n j).hom.1) ((Finset.sum_apply n _ fun i => ev S j (A i)).symm.trans e)
      (Fintype.linearIndependent_iff.2 fun g y => congrFun (l g (k _ (.sum _ _ _ fun i _ => (S.homogeneous_of_iterated_operator (h _).2.2 n).C_mul _)
        (by simpa only [map_sum, map_mul, bind₁_C_right, aeval_C, Algebra.smul_def] using y))))
      (fun i x y => Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, b i x y⟩) i
    have q := Finset.sum_le_card_nsmul _ _ _ fun i (_ : i ∈ Finset.univ) => a i
    rw [← Finset.mul_sum, Finset.card_fin, smul_eq_mul, mul_assoc] at q
    have q := (Nat.mul_le_mul_left _ Finset.card_biUnion_le).trans (Nat.le_of_mul_le_mul_left q r.succ_pos)
    exact (Nat.mul_le_mul_left c this).trans (by nlinarith)

end AlgebraicCoordinates_1.admissible_local_sections.U
