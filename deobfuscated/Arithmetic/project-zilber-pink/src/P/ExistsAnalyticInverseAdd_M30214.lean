import P.DerivationCoordinateValuation_M43076

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.PadicIntertwinerCompatibility.X
open Matrix Filter Topology
theorem exi_104 {A : Type} [NormedCommRing A] [IsUltrametricDist A] [CompleteSpace A] [NormOneClass A] {κ : Type} [Fintype κ]
    [DecidableEq κ] {B : Matrix κ κ A} {r : ℝ} (tendsto_inv_pow_at_top_zero : 0 ≤ r) (r1 : r < 1) (h : NormalizedWeightCoordinates r (B - 1)) : ∃ B', B * B' = 1 ∧ NormalizedWeightCoordinates 1 B' := by
  have h' : NormalizedWeightCoordinates r (1 - B) := by simpa using exi_106 h
  have exists_uniform_valuation_bound_of_is_algebraic : ∀ n : ℕ, NormalizedWeightCoordinates (1 * r ^ n) ((1 - B) ^ n) := fun n => by
    induction n with
    | zero => simpa using tendsto_of_flat_valuation_transfer
    | succ n ih => rw [pow_succ, pow_succ, ← mul_assoc]; exact mul (by positivity) tendsto_inv_pow_at_top_zero ih h'
  obtain ⟨L, t⟩ := uniform_bound_of_projective_generators (fun n => ∑ i ∈ Finset.range n, (1 - B) ^ i) r1 fun n => by
    rw [Finset.sum_range_succ, add_sub_cancel_left]; exact exists_uniform_valuation_bound_of_is_algebraic n
  refine ⟨L, (sub_eq_zero.1 (eval_eq_zero_iff_of_equiv fun ε e => mono (normalized_weight_coordinates_of_tendsto ((t.const_mul B).const_sub 1) (exists_iterate_stable_prime_subset (C := 1) tendsto_inv_pow_at_top_zero r1)
    (.of_forall fun n => ?_)) e.le)).symm, normalized_weight_coordinates_of_tendsto t tendsto_const_nhds (.of_forall fun n => pol_100 _ _ zero_le_one fun i _ =>
      mono (exists_uniform_valuation_bound_of_is_algebraic i) (by simpa using pow_le_one₀ tendsto_inv_pow_at_top_zero r1.le))⟩
  have := mul_neg_geom_sum (1 - B) n
  rw [sub_sub_cancel] at this
  rw [this, sub_sub_cancel]; exact exists_uniform_valuation_bound_of_is_algebraic n
theorem exists_extension_of_transcendence_basis : valuation_condition_16 := by
  intro h_arg_3439 HH HD residue_subgroup p _ S ζ A c T N hN
  obtain ⟨N', hN', l', t⟩ := h_arg_3439 p S ζ A c T N hN
  obtain ⟨γ, hγ, c1, z0, cont_diff_at_smul_fderiv_apply⟩ := deep T hN' (ε := 1 / 2) (by norm_num)
  have h_loc_3893 := l' hγ
  have nN := (T.exists_spanning_field_generators N hN).1
  have exists_alg_equiv_of_fixed_values : ∀ g, ∀ h ∈ N ⊓ S.χ.ker, g⁻¹ * h * g ∈ N ⊓ S.χ.ker := fun g h hh => by
    simpa using (inferInstance : (N ⊓ S.χ.ker).Normal).conj_mem h hh g⁻¹
  have q0 := quadratic_form_pos (p := p)
  have bracket_quadratic_form_le := strict_antitone_on_indices (p := p)
  have p0 : (0 : ℝ) < p := inv_pos.1 q0
  have ql : ∀ n : ℕ, (p : ℝ)⁻¹ ^ (n + 1) < 1 := fun n => pow_lt_one₀ q0.le bracket_quadratic_form_le n.succ_ne_zero
  let F : Subring S.Λ :=
    { carrier := {x | S.ThetaLevelHypotheses (N ⊓ S.χ.ker) x}
      mul_mem' := fun a b g hg => by rw [map_mul, a g hg, b g hg]
      one_mem' := fun g _ => map_one _
      add_mem' := fun a b g hg => by rw [map_add, a g hg, b g hg]
      zero_mem' := fun g _ => map_zero _
      neg_mem' := fun a g hg => by rw [map_neg, a g hg] }
  have cl : IsClosed (F : Set S.Λ) := by
    have : (F : Set S.Λ) = ⋂ g ∈ N ⊓ S.χ.ker, {x | S.a g x = x} := by ext x; simp only [Set.mem_iInter]; rfl
    rw [this]
    exact isClosed_biInter fun g _ => isClosed_eq (AddMonoidHomClass.isometry_of_norm (S.a g) (T.iso g)).continuous continuous_id
  have : CompleteSpace F := cl.completeSpace_coe
  have st : ∀ x ∈ F, (S.a γ : S.Λ →+* S.Λ) x ∈ F := fun x hx g hg => by
    show S.a g (S.a γ x) = S.a γ x
    conv_rhs => rw [← hx _ (exists_alg_equiv_of_fixed_values γ g hg)]
    rw [← AlgEquiv.mul_apply, ← AlgEquiv.mul_apply, ← map_mul, ← map_mul]; congr 2; group
  refine ⟨‖S.z γ‖⁻¹, fun κ _ _ ρ hc hm hr => ?_⟩
  have finite_prime_condition_of_max_valuation_diff : (p : ℝ)⁻¹ ^ 19 * ((p : ℝ) ^ 5) ^ 3 = (p : ℝ)⁻¹ ^ 4 := by
    rw [show (p : ℝ)⁻¹ ^ 19 * ((p : ℝ) ^ 5) ^ 3 = (p : ℝ)⁻¹ ^ 4 * ((p : ℝ)⁻¹ * p) ^ 15 by ring, inv_mul_cancel₀ p0.ne', one_pow, mul_one]
  have h_loc_20274 : (p : ℝ)⁻¹ ^ 20 * p = (p : ℝ)⁻¹ ^ 19 := by field_simp
  obtain ⟨B₁, evr_100, blm_100⟩ := HH p S ζ A c T κ ρ hc N hN _ hm (by positivity) (h_loc_20274 ▸ ql 18) hr
  rw [h_loc_20274] at evr_100
  have automorphy_factor_action : ∀ (B : Matrix κ κ S.Λ), ∀ g ∈ N, ∀ g' ∈ N, S.up (ρ (g * g')) * B.map (S.a (g * g')) =
      S.up (ρ g) * (S.up (ρ g') * B.map (S.a g')).map (S.a g) := fun B g hg g' hg' => by
    simp only [matrix_map_action_mul_1, map_matrix_up, matrix_map_action_mul, hm.2 g hg g' hg', up_mul_1, Matrix.mul_assoc]
  have galois_valuation_estimate : ∀ (B B' : Matrix κ κ S.Λ) (g : S.G) (ε : ℝ), 0 ≤ ε → B * B' = 1 → NormalizedWeightCoordinates 1 B → NormalizedWeightCoordinates 1 B' → NormalizedWeightCoordinates ε (ρ g - 1) →
      NormalizedWeightCoordinates ε (B.map (S.a g) - B) → NormalizedWeightCoordinates ε (B' * (S.up (ρ g) * B.map (S.a g)) - 1) := fun B B' g ε e a x y u v => by
    have := normalized_weight_coordinates_mul e y (add (normalized_weight_coordinates_mul_1 e (normalized_weight_up S u) (normalized_weight_coordinates_map T g x)) v)
    rwa [up_sub, opposite_weight_eq_one, Matrix.sub_mul, Matrix.one_mul, sub_add_sub_cancel, Matrix.mul_sub, mul_eq_one_comm.1 a] at this
  obtain ⟨B₁', ist_101, ite_101⟩ := exi_104 (by positivity) (ql 18) evr_100
  have mat_105 : ∀ i j, (B₁' * (S.up (ρ γ) * B₁.map (S.a γ))) i j ∈ F := fun i j g hg => by
    have a : B₁'.map (S.a g) = B₁' * S.up (ρ g) := by
      calc _ = B₁' * (S.up (ρ g) * B₁.map (S.a g)) * B₁'.map (S.a g) := by rw [blm_100 g hg, mul_eq_one_comm.1 ist_101, Matrix.one_mul]
        _ = _ := by rw [Matrix.mul_assoc, Matrix.mul_assoc, ← matrix_map_action_mul_1, ist_101, map_one_matrix, Matrix.mul_one]
    have : (B₁' * (S.up (ρ γ) * B₁.map (S.a γ))).map (S.a g) = B₁' * (S.up (ρ γ) * B₁.map (S.a γ)) := by
      rw [matrix_map_action_mul_1, a, Matrix.mul_assoc, ← automorphy_factor_action B₁ g hg.1 γ h_loc_3893, show g * γ = γ * (γ⁻¹ * g * γ) by group,
        automorphy_factor_action B₁ γ h_loc_3893 _ (exists_alg_equiv_of_fixed_values γ g hg).1, blm_100 _ (exists_alg_equiv_of_fixed_values γ g hg)]
    exact congrFun (congrFun this i) j
  have number_field_pair_height : NormalizedWeightCoordinates ((p : ℝ)⁻¹ ^ 19) (B₁' * (S.up (ρ γ) * B₁.map (S.a γ)) - 1) :=
    galois_valuation_estimate _ _ _ _ (by positivity) ist_101 (mab_100 (ql 18).le evr_100) ite_101 (mono (hr γ h_loc_3893) (pow_le_pow_of_le_one q0.le bracket_quadratic_form_le.le (by norm_num))) (by
      have := fg_adjoin_and_is_transcendence_basis (normalized_weight_coordinates_map T γ evr_100) evr_100
      rwa [map_action_sub, map_one_matrix, sub_sub_sub_cancel_right] at this)
  have m1 : ∀ X : Matrix κ κ F, (X - 1).map F.subtype = X.map F.subtype - 1 := fun X => by
    rw [Matrix.map_sub _ (map_sub _), Matrix.map_one _ (map_zero _) (map_one _)]
  obtain ⟨B₂, U', d1, d2, d3, analytic_complexity_bound⟩ := HD F ((S.a γ : S.Λ →+* S.Λ).restrict F F st) (p ^ 5) ((p : ℝ)⁻¹ ^ 19)
    (one_le_pow₀ (by exact_mod_cast (Fact.out : p.Prime).pos)) (by positivity)
    (lt_of_eq_of_lt finite_prime_condition_of_max_valuation_diff (ql 3)) (fun x => T.iso γ x) (fun x => by
      obtain ⟨x₀, y, a, b, d, e, f⟩ := (t γ hγ c1 x x.2).1
      refine ⟨⟨x₀, ?_⟩, ⟨y, a⟩, Subtype.ext b, Subtype.ext d, e, f⟩
      rw [eq_sub_of_add_eq d.symm]; exact F.sub_mem x.2 (F.sub_mem (st y a) a))
    κ (Matrix.of fun i j => ⟨_, mat_105 i j⟩) fun i j => by
      have := congrFun (congrFun (m1 (Matrix.of fun i j => ⟨_, mat_105 i j⟩)) i) j
      exact le_of_eq_of_le (congrArg (fun x : S.Λ => ‖x‖) this) (number_field_pair_height i j)
  rw [show (p : ℝ)⁻¹ ^ 19 * p ^ 5 = (p : ℝ)⁻¹ ^ 14 by field_simp] at d1 d2
  have h_loc_7169 : NormalizedWeightCoordinates ((p : ℝ)⁻¹ ^ 14) (B₂.map F.subtype - 1) := m1 B₂ ▸ d1
  have h_loc_9581 : NormalizedWeightCoordinates ((p : ℝ)⁻¹ ^ 14) (U'.map F.subtype - 1) := m1 U' ▸ d2
  have h_loc_23537 : B₁' * (S.up (ρ γ) * B₁.map (S.a γ)) * (B₂.map F.subtype).map (S.a γ) = B₂.map F.subtype * U'.map F.subtype := by
    have := congrArg (fun X => X.map F.subtype) analytic_complexity_bound
    simp only [Matrix.map_mul] at this
    exact this
  have fU : ∀ g ∈ N, ‖S.z g‖ ≤ ‖S.z γ‖ → (U'.map F.subtype).map (S.a g) = U'.map F.subtype := fun g hg l => by
    ext i j; exact (t γ hγ c1 _ (U' i j).2).2.2 (congrArg Subtype.val (congrFun (congrFun d3 i) j)) g hg l
  have spec_sup_to_inverse : ∀ g ∈ N ⊓ S.χ.ker, (B₂.map F.subtype).map (S.a g) = B₂.map F.subtype := fun g hg => by ext i j; exact (B₂ i j).2 g hg
  generalize B₂.map F.subtype = D at *
  generalize U'.map F.subtype = U at *
  obtain ⟨D', derivation_coordinate_eq_sum, deriv_eq_sub_base_value⟩ := exi_104 (by positivity) (ql 13) h_loc_7169
  have power_bounds_of_rank_le : NormalizedWeightCoordinates 1 (B₁ * D) := normalized_weight_coordinates_mul zero_le_one (mab_100 (ql 18).le evr_100) (mab_100 (ql 13).le h_loc_7169)
  have h_loc_9824 : NormalizedWeightCoordinates 1 (D' * B₁') := normalized_weight_coordinates_mul zero_le_one deriv_eq_sub_base_value ite_101
  have mem_period_index_set : B₁ * D * (D' * B₁') = 1 := by rw [Matrix.mul_assoc, ← Matrix.mul_assoc D, derivation_coordinate_eq_sum, Matrix.one_mul, ist_101]
  have tez_100 : ∀ g ∈ N ⊓ S.χ.ker, S.up (ρ g) * (B₁ * D).map (S.a g) = B₁ * D := fun g hg => by
    rw [matrix_map_action_mul_1, spec_sup_to_inverse g hg, ← Matrix.mul_assoc, blm_100 g hg]
  have twm_100 : S.up (ρ γ) * (B₁ * D).map (S.a γ) = B₁ * D * U := by
    rw [Matrix.mul_assoc B₁, ← h_loc_23537, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ist_101, Matrix.one_mul, matrix_map_action_mul_1, Matrix.mul_assoc]
  generalize B₁ * D = B at *
  generalize D' * B₁' = B' at *
  have iB' := mul_eq_one_comm.1 mem_period_index_set
  have sum_range_mul_projector : ∀ g ∈ N, ‖S.z g‖ ≤ ‖S.z γ‖ → ∀ k : ℕ, (U ^ k).map (S.a g) = U ^ k := fun g hg l k => by
    induction k with
    | zero => rw [pow_zero, map_one_matrix]
    | succ k ih => rw [pow_succ, matrix_map_action_mul_1, ih, fU g hg l]
  have analytic_tensor_entry : ∀ k : ℕ, S.up (ρ (γ ^ k)) * B.map (S.a (γ ^ k)) = B * U ^ k ∧ NormalizedWeightCoordinates 1 (U ^ k) := fun k => by
    induction k with
    | zero => rw [pow_zero, pow_zero, hm.1, opposite_weight_eq_one, matrix_map_identity_action, Matrix.one_mul, Matrix.mul_one]; exact ⟨rfl, tendsto_of_flat_valuation_transfer⟩
    | succ k ih =>
      rw [pow_succ', automorphy_factor_action B γ h_loc_3893 _ (N.pow_mem h_loc_3893 k), ih.1, matrix_map_action_mul_1, sum_range_mul_projector γ h_loc_3893 le_rfl, ← Matrix.mul_assoc, twm_100, pow_succ', Matrix.mul_assoc]
      exact ⟨rfl, normalized_weight_coordinates_mul zero_le_one (mab_100 (ql 13).le h_loc_9581) ih.2⟩
  obtain ⟨⟨Θ, t1, t2⟩, matrix_submodule_bound_combined⟩ := residue_subgroup p S κ U ((S.χ γ : ℤ_[p]) : ℚ_[p]) c T.odd
    (mono h_loc_9581 (by simpa using pow_le_pow_of_le_one q0.le bracket_quadratic_form_le.le (by norm_num : 1 ≤ 14))) (cont_diff_at_smul_fderiv_apply.trans_lt (by norm_num))
    (sub_ne_zero.1 (norm_pos_iff.1 z0))
  have ap : ∀ g ∈ N, ‖S.z g‖ ≤ ‖S.z γ‖ → ∀ ε : ℝ, 0 < ε → ∃ k : ℕ, NormalizedWeightCoordinates ε (B' * (S.up (ρ g) * B.map (S.a g)) - U ^ k) ∧
      ‖((S.χ γ : ℤ_[p]) : ℚ_[p]) ^ k - (S.χ g : ℤ_[p])‖ ≤ ε := fun g hg l ε e => by
    obtain ⟨commutator_eq_generator, ha, ha'⟩ := hc ε e
    obtain ⟨ScaleDominates, hb, hb'⟩ := (T.exists_spanning_field_generators N hN).2.2.1 commutator_eq_generator ha
    obtain ⟨M, hM, hM1, hM2⟩ := jacobian_common_zero T B e hb
    obtain ⟨η, eta_pos, hη⟩ := (T.exists_spanning_field_generators M hM).2.2.2
    obtain ⟨k, hk⟩ := matrix_submodule_bound_combined _ (min ε η) l (lt_min e eta_pos)
    obtain ⟨g₁, h1, h2⟩ := hη (S.χ ((γ ^ k)⁻¹ * g)) (by
      have : (S.χ ((γ ^ k)⁻¹ * g)).1 - 1 = -(((S.χ γ ^ k)⁻¹).1 * ((S.χ γ).1 ^ k - (S.χ g).1)) := by
        rw [map_mul, map_inv, map_pow, mul_sub, ← Units.val_pow_eq_pow_val, Units.inv_mul, Units.val_mul, neg_sub]
      rw [this, norm_neg, norm_mul, PadicInt.norm_units, one_mul, PadicInt.norm_def]
      simpa using hk.trans (min_le_right _ _))
    have h_loc_23173 := (hb' (hM1 h1)).1
    have h_loc_18960 := N.pow_mem h_loc_3893 k
    have hh : (γ ^ k)⁻¹ * g * g₁⁻¹ ∈ N ⊓ S.χ.ker := ⟨N.mul_mem (N.mul_mem (N.inv_mem h_loc_18960) hg) (N.inv_mem h_loc_23173), by
      show S.χ _ = 1
      rw [map_mul, ← h2, map_inv, mul_inv_cancel]⟩
    refine ⟨k, ?_, hk.trans (min_le_left _ _)⟩
    have x := galois_valuation_estimate B B' g₁ ε e.le mem_period_index_set power_bounds_of_rank_le h_loc_9824 (ha' _ (hb' (hM1 h1)).2) (hM2 _ h1)
    have y : S.up (ρ g₁) * B.map (S.a g₁) = B * (B' * (S.up (ρ g₁) * B.map (S.a g₁))) := by
      rw [← Matrix.mul_assoc B, mem_period_index_set, Matrix.one_mul]
    generalize B' * (S.up (ρ g₁) * B.map (S.a g₁)) = W at x y
    have := normalized_weight_coordinates_mul e.le (analytic_tensor_entry k).2 (normalized_weight_coordinates_map T (γ ^ k) (normalized_weight_coordinates_map T ((γ ^ k)⁻¹ * g * g₁⁻¹) x))
    generalize hh' : (γ ^ k)⁻¹ * g * g₁⁻¹ = h at this hh
    have eg : g = γ ^ k * (h * g₁) := by rw [← hh']; group
    rw [eg, automorphy_factor_action B _ h_loc_18960 _ (N.mul_mem hh.1 h_loc_23173), automorphy_factor_action B _ hh.1 _ h_loc_23173, y, matrix_map_action_mul_1 S h, ← Matrix.mul_assoc _ (B.map _), tez_100 h hh, matrix_map_action_mul_1,
      ← Matrix.mul_assoc _ (B.map _), (analytic_tensor_entry k).1, Matrix.mul_assoc B, ← Matrix.mul_assoc B', iB', Matrix.one_mul]
    rwa [map_action_sub, map_action_sub, map_one_matrix, map_one_matrix, Matrix.mul_sub, Matrix.mul_one] at this
  obtain ⟨UnitRatioConditions, hc', lc⟩ := T.exists_bounded_eliminant_of_invariant_family _ z0
  obtain ⟨M, hM, exists_uniform_length_of_degree_growth⟩ := (T.exists_spanning_field_generators N hN).2.2.1 UnitRatioConditions hc'
  refine ⟨B * Θ * B', ⟨B, B', (‖S.z γ‖ ^ 2)⁻¹, M, hM, mem_period_index_set, fun g hg => ⟨fun i j k hk => ?_, ?_⟩⟩,
    normalized_weight_coordinates_mul_1 (by positivity) (normalized_weight_coordinates_mul (by positivity) power_bounds_of_rank_le t1) h_loc_9824⟩
  · rw [Matrix.mul_assoc]
    suffices h : (B' * (S.up (ρ g) * B.map (S.a g))).map (S.a k) = B' * (S.up (ρ g) * B.map (S.a g)) from
      congrFun (congrFun h i) j
    refine sub_eq_zero.1 (eval_eq_zero_iff_of_equiv fun ε e => ?_)
    obtain ⟨n, a, -⟩ := ap g (exists_uniform_length_of_degree_growth hg).1 (lc g (exists_uniform_length_of_degree_growth hg).2) ε e
    have := fg_adjoin_and_is_transcendence_basis (normalized_weight_coordinates_map T k a) a
    rwa [map_action_sub, sum_range_mul_projector k (exists_uniform_length_of_degree_growth hk).1 (lc k (exists_uniform_length_of_degree_growth hk).2), sub_sub_sub_cancel_right] at this
  · have e : S.up (ρ g) * B.map (S.a g) * B' - 1 - S.z g • (B * Θ * B') =
        B * (B' * (S.up (ρ g) * B.map (S.a g)) - 1 - S.z g • Θ) * B' := by
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, mem_period_index_set, Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc,
        Matrix.one_mul]
    rw [e]
    refine normalized_weight_coordinates_mul_1 (by positivity) (normalized_weight_coordinates_mul (by positivity) power_bounds_of_rank_le ?_) h_loc_9824
    rcases (norm_nonneg (S.z g)).eq_or_lt with z | z
    · have z' : S.z g = 0 := norm_eq_zero.1 z.symm
      have : S.χ g = 1 := Units.ext (Subtype.ext (sub_eq_zero.1 z'))
      rw [tez_100 g ⟨(exists_uniform_length_of_degree_growth hg).1, this⟩, iB', z']
      simpa using exists_bounded_local_ideal_expansion (le_refl (0 : ℝ))
    obtain ⟨n, a, b⟩ := ap g (exists_uniform_length_of_degree_growth hg).1 (lc g (exists_uniform_length_of_degree_growth hg).2) (‖S.z g‖ ^ 2) (by positivity)
    have map_zeta_ratio_inv_action := (norm_add_one_and_norm_le_one S g).2
    have ist_101 : 1 ≤ ‖S.z γ‖⁻¹ := (one_le_inv₀ z0).2 (norm_add_one_and_norm_le_one S γ).2
    have x : ‖((S.χ γ : ℤ_[p]) : ℚ_[p]) ^ n - 1‖ ≤ ‖S.z g‖ := by
      rw [← sub_add_sub_cancel _ ((S.χ g : ℤ_[p]) : ℚ_[p])]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (b.trans (by nlinarith)) le_rfl)
    have := add (add (mono a (s := (‖S.z γ‖ ^ 2)⁻¹ * ‖S.z g‖ ^ 2) (le_mul_of_one_le_left (by positivity) (by
        rw [← inv_pow]; exact one_le_pow₀ ist_101)))
      (mono (t2 n) (by rw [div_eq_inv_mul]; exact mul_le_mul_of_nonneg_left (by gcongr) (by positivity))))
      (mono (quadratic_sub_and_cross_le b t1) (by
        rw [mul_comm, ← inv_pow]
        exact mul_le_mul_of_nonneg_right (le_self_pow₀ ist_101 two_ne_zero) (by positivity)))
    convert this using 1
    simp only [LocalMatrixApproximation.z, sub_smul]; abel
end finite_scale_index.PadicIntertwinerCompatibility.X
