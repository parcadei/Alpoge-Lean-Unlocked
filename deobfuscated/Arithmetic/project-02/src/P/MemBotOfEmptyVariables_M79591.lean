import P.IsSubadditiveDegree_M76460
import P.EventuallyPlaneIntegralEstimate_M51342

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.ValuedSubspaces

open Module IntermediateFieldIndependence_2 IntermediateField
open scoped NNReal Classical Matrix

namespace is_valuation_independent

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω}


theorem valuation_ratio_mono {x y : ℝ≥0} (hx : 0 < x) (hy : 0 < y) : eta_100 x ≤ eta_100 y ↔ y ≤ x := by
  unfold eta_100
  rw [neg_le_neg_iff, Real.log_le_log_iff (by exact_mod_cast hy) (by exact_mod_cast hx)]
  exact_mod_cast Iff.rfl

theorem sum_fiber_eq_sum_sigma {r : ℕ} (v : Fin r → Ω) : ∑ i, v i • (1 : Matrix (Fin r) (Fin r) Ω) i = v := by
  ext j
  simp [Finset.sum_apply, Matrix.one_apply]

theorem exists_rational_shift (s δ J : ℝ) (hδ : 0 < δ) (blo_104 : -s < J) :
    ∃ q : ℚ, 0 ≤ q ∧ q ≤ 1 ∧ 0 ≤ s + q * J ∧ s + q * J ≤ max 0 s + δ := by
  by_cases hs : 0 ≤ s
  · exact ⟨0, le_rfl, zero_le_one, by simpa using hs, by simp [hs, hδ.le]⟩
  replace hs := not_le.1 hs
  have h_loc_16021 : 0 < J := by linarith
  have ha : -s / J < min 1 ((-s + δ) / J) := by
    refine lt_min ?_ ?_
    · rw [div_lt_one h_loc_16021]; exact blo_104
    · exact div_lt_div_of_pos_right (by linarith) h_loc_16021
  obtain ⟨q, tangent_size_one_of_height_axioms, rat_norm_inv_two_le_one⟩ := exists_rat_btwn ha
  have h1 : -s < q * J := by rwa [div_lt_iff₀ h_loc_16021] at tangent_size_one_of_height_axioms
  have h2 : (q : ℝ) * J < -s + δ := by
    have := (lt_min_iff.1 rat_norm_inv_two_le_one).2
    rwa [lt_div_iff₀ h_loc_16021] at this
  have h0 : (0 : ℝ) < q := lt_trans (div_pos (by linarith) h_loc_16021) tangent_size_one_of_height_axioms
  refine ⟨q, by exact_mod_cast h0.le, by exact_mod_cast (lt_min_iff.1 rat_norm_inv_two_le_one).1.le, by linarith, ?_⟩
  rw [max_eq_left hs.le]
  linarith

theorem mem_bot_of_empty_variables (c : L) : t - algebraMap L Ω c ∈ (IterateUpperBound.box_parametrization_bot : IterateUpperBound L t).1 := by
  have h := (⊥ : IntermediateField L⟮t⟯ Ω).algebraMap_mem
    ((⟨t, IntermediateField.mem_adjoin_simple_self L t⟩ : L⟮t⟯) - ⟨algebraMap L Ω c, L⟮t⟯.algebraMap_mem c⟩)
  simp only [map_sub] at h
  exact h

theorem unique_close_constant (b : AbsoluteValueExtensionPoint L t) {c c' : L} (h : b.1 (t - algebraMap L Ω c) < 1)
    (h' : b.1 (t - algebraMap L Ω c') < 1) : c = c' := by
  by_contra eva_108
  have e := b.modular_multiplier_eq_one (sub_ne_zero.2 (Ne.symm eva_108))
  have : b.1 (algebraMap L Ω (c' - c)) < 1 := by
    have : algebraMap L Ω (c' - c) = (t - algebraMap L Ω c) - (t - algebraMap L Ω c') := by
      rw [map_sub]; ring
    rw [this]
    exact lt_of_le_of_lt (b.1.map_sub _ _) (max_lt h h')
  exact absurd e this.ne

theorem exists_finite_place_control (hB : TrivialPolynomialReduction L t) (exi_136 : ValuationActionHypotheses L t) {p : AbsoluteValueExtensionPoint L t → Prop} (hp : uniform_extension_property p) (J : ℕ) :
    ∃ T : Finset L, T.card = J ∧ ∀ c ∈ T, ∀ b : AbsoluteValueExtensionPoint L t, b.1 (t - algebraMap L Ω c) < 1 → p b := by
  obtain ⟨s, hs⟩ := exi_136.finite IterateUpperBound.box_parametrization_bot p hp
  have hfin : {c : L | ∃ b' ∈ s, b'.1 (t - algebraMap L Ω c) < 1}.Finite := by
    have h1 : (⋃ b' ∈ (s : Set (AbsoluteValueExtensionPoint L t)), {c : L | b'.1 (t - algebraMap L Ω c) < 1}).Finite :=
      s.finite_toSet.biUnion fun b' _ => Set.Subsingleton.finite fun c hc c' hc' => unique_close_constant b' hc hc'
    refine h1.subset ?_
    rintro c ⟨b', hb', h⟩
    exact Set.mem_biUnion hb' h
  have := hB.char
  have : Infinite L := CharZero.infinite L
  obtain ⟨T, hT, hc⟩ := hfin.infinite_compl.exists_subset_card_eq J
  refine ⟨T, hc, fun c h_loc_6340 b hb => (hs b).resolve_right ?_⟩
  rintro ⟨b', hb', e⟩
  exact hT h_loc_6340 ⟨b', hb', by rwa [← e _ (mem_bot_of_empty_variables c)]⟩



def affine_ratio_relations (t : Ω) (T : Finset L) : Ω := ∏ c ∈ T, (t - algebraMap L Ω c)

theorem affine_ratio_relations_ne_zero (hB : TrivialPolynomialReduction L t) (T : Finset L) : affine_ratio_relations t T ≠ 0 := by
  refine Finset.prod_ne_zero_iff.2 fun c _ => sub_ne_zero.2 fun h => hB.trans ?_
  rw [h]
  exact isAlgebraic_algebraMap c

theorem exists_close_constant_of_ratio (b : AbsoluteValueExtensionPoint L t) (T : Finset L) (h : b.1 (affine_ratio_relations t T) < 1) : ∃ c ∈ T,
    b.1 (t - algebraMap L Ω c) < 1 ∧ b.1 (affine_ratio_relations t T) = b.1 (t - algebraMap L Ω c) ∧ b.1 t ≤ 1 := by
  obtain ⟨c, hc, hlt⟩ : ∃ c ∈ T, b.1 (t - algebraMap L Ω c) < 1 := by
    by_contra hn
    push Not at hn
    refine absurd h (not_lt.2 ?_)
    rw [affine_ratio_relations, map_prod]
    exact Finset.one_le_prod hn
  refine ⟨c, hc, hlt, ?_, ?_⟩
  · rw [affine_ratio_relations, map_prod, ← Finset.mul_prod_erase T _ hc, Finset.prod_eq_one, mul_one]
    intro c' hc'
    have eva_108 : c ≠ c' := (Finset.ne_of_mem_erase hc').symm
    have e : t - algebraMap L Ω c' = (t - algebraMap L Ω c) + algebraMap L Ω (c - c') := by
      rw [map_sub]; ring
    rw [e, Valuation.map_add_eq_of_lt_right, b.modular_multiplier_eq_one (sub_ne_zero.2 eva_108)]
    rwa [b.modular_multiplier_eq_one (sub_ne_zero.2 eva_108)]
  · have e := b.1.map_add (t - algebraMap L Ω c) (algebraMap L Ω c)
    rw [sub_add_cancel] at e
    exact e.trans (max_le hlt.le (b.valuation_algebra_map_le_one c))

theorem bounded_lattice_coordinates (b : AbsoluteValueExtensionPoint L t) (T : Finset L) :
    eta_100 (b.1 (affine_ratio_relations t T)) - T.card * eta_100 (max 1 (b.1 t)) = if b.1 (affine_ratio_relations t T) < 1 then eta_100 (b.1 (affine_ratio_relations t T)) else 0 := by
  split_ifs with h
  · obtain ⟨c, -, -, -, ht⟩ := exists_close_constant_of_ratio b T h
    simp [max_eq_left ht, multiplier_one]
  by_cases ht : b.1 t ≤ 1
  · have hle : b.1 (affine_ratio_relations t T) ≤ 1 := by
      rw [affine_ratio_relations, map_prod]
      exact Finset.prod_le_one fun c _ => b.1.map_sub_le ht (b.valuation_algebra_map_le_one c)
    have e : b.1 (affine_ratio_relations t T) = 1 := le_antisymm hle (not_lt.1 h)
    simp [e, max_eq_left ht, multiplier_one]
  · push Not at ht
    have e : b.1 (affine_ratio_relations t T) = b.1 t ^ T.card := by
      rw [affine_ratio_relations, map_prod, ← Finset.prod_const]
      refine Finset.prod_congr rfl fun c _ => Valuation.map_sub_eq_of_lt_left _ ?_
      exact lt_of_le_of_lt (b.valuation_algebra_map_le_one c) ht
    rw [e, matrix_bounds_of_pow, max_eq_right ht.le]
    ring



variable {r : ℕ}

theorem identity_valued_family (k : NormalLevelSubgroup) (hB : TrivialPolynomialReduction L t) {ν : AbsoluteValueExtensionPoint L t → (Fin r → Ω) → ℝ≥0}
    (hν : is_bounded_subspace ν (⊤ : Submodule Ω (Fin r → Ω))) (κ : Fin r → Ω) :
    uniform_extension_property fun b : AbsoluteValueExtensionPoint L t => valued_family_condition b.1 (ν b) (1 : Matrix (Fin r) (Fin r) Ω) ∧ ∀ i, b.1 (κ i) ≤ 1 := by
  have dl := k.valuation_group_data.degree L Ω t hB (Fin r → Ω) (Fin r → Ω) (Fin r → Ω)
  have commuting_matrix_polynomial_relation : Submodule.span Ω (Set.range (1 : Matrix (Fin r) (Fin r) Ω)) = ⊤ := by
    refine Submodule.eq_top_iff'.2 fun v => ?_
    rw [← sum_fiber_eq_sum_sigma v]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hli : LinearIndependent Ω (1 : Matrix (Fin r) (Fin r) Ω) := by
    have e : (1 : Matrix (Fin r) (Fin r) Ω) = ⇑(Pi.basisFun Ω (Fin r)) := by
      ext i j
      simp [Matrix.one_apply, Pi.single_apply, eq_comm]
    rw [e]
    exact (Pi.basisFun Ω (Fin r)).linearIndependent
  have h1 := (dl.basis ν r (1 : Matrix (Fin r) (Fin r) Ω) (by rw [commuting_matrix_polynomial_relation]; exact hν) hli).2.2.2
  have h2 := integral_family_bound (k.valuation_matrix_of_block_normal_form hB) (Finset.univ.image κ)
  exact uniform_extension_mono ((k.valuation_matrix_of_block_normal_form hB).both _ _ h1 h2) fun b hb =>
    ⟨hb.1, fun i => (hb.2 (κ i) (Finset.mem_image_of_mem κ (Finset.mem_univ i))).1⟩

theorem local_implicit_function_estimate (hB : TrivialPolynomialReduction L t) (π : Ω) (q : ℚ) : ∃ u : Ω, u ^ q.den = π ^ q.num.toNat := by
  have := hB.closed
  exact IsAlgClosed.exists_pow_nat_eq _ q.den_pos

theorem ne_zero_of_pow_eq_pow {π u : Ω} {q : ℚ} (hπ : π ≠ 0) (hu : u ^ q.den = π ^ q.num.toNat) : u ≠ 0 := by
  rintro rfl
  rw [zero_pow q.den_pos.ne'] at hu
  exact pow_ne_zero _ hπ hu.symm

theorem log_weight_rational_power {b : Valuation Ω ℝ≥0} {π u : Ω} {q : ℚ} (hq : 0 ≤ q) (hu : u ^ q.den = π ^ q.num.toNat) :
    eta_100 (b u) = q * eta_100 (b π) := by
  have h := congrArg (fun x => eta_100 (b x)) hu
  simp only [map_pow, matrix_bounds_of_pow] at h
  have hn : ((q.num.toNat : ℕ) : ℝ) = q.num := by
    exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.2 hq)
  rw [hn] at h
  have hd : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
  rw [Rat.cast_def, div_mul_eq_mul_div, eq_div_iff hd.ne']
  linarith

theorem root_abs_le_of_coeff_bound {b : Valuation Ω ℝ≥0} {π u : Ω} {q : ℚ} (tan_101 : 0 ≤ q) (tangent_size_one_of_height_axioms : q ≤ 1) (hπ : π ≠ 0)
    (hu : u ^ q.den = π ^ q.num.toNat) (h : b π < 1) : b u ≤ 1 ∧ b π ≤ b u := by
  have e := log_weight_rational_power (b := b) tan_101 hu
  have h_lt_448 : 0 < b π := zero_lt_iff.2 ((Valuation.ne_zero_iff b).2 hπ)
  have pu : 0 < b u := zero_lt_iff.2 ((Valuation.ne_zero_iff b).2 (ne_zero_of_pow_eq_pow hπ hu))
  have analytic_at_of_local_condition : 0 ≤ eta_100 (b π) := by
    rw [← multiplier_one]
    exact (valuation_ratio_mono one_pos h_lt_448).2 h.le
  have h_ne_zero_835 : (q : ℝ) ≤ 1 := by exact_mod_cast tangent_size_one_of_height_axioms
  have h_ne_zero_449 : (0 : ℝ) ≤ q := by exact_mod_cast tan_101
  constructor
  · refine (valuation_ratio_mono one_pos pu).1 ?_
    rw [multiplier_one, e]
    exact mul_nonneg h_ne_zero_449 analytic_at_of_local_condition
  · refine (valuation_ratio_mono pu h_lt_448).1 ?_
    rw [e]
    exact mul_le_of_le_one_left analytic_at_of_local_condition h_ne_zero_835

def lift_invariant_family (ν : AbsoluteValueExtensionPoint L t → (Fin r → Ω) → ℝ≥0) (π : Ω) (u : Fin r → Ω) : AbsoluteValueExtensionPoint L t → (Fin r → Ω) → ℝ≥0 :=
  fun b v => if b.1 π < 1 then Finset.univ.sup fun i => b.1 (u i * v i) else ν b v

theorem lift_invariant_family_apply {ν : AbsoluteValueExtensionPoint L t → (Fin r → Ω) → ℝ≥0} {π : Ω} {u : Fin r → Ω} {b : AbsoluteValueExtensionPoint L t} (h : b.1 π < 1)
    (v : Fin r → Ω) : lift_invariant_family ν π u b v = Finset.univ.sup fun i => b.1 (u i * v i) := by
  simp [lift_invariant_family, h]

theorem lift_invariant_family_eq {ν : AbsoluteValueExtensionPoint L t → (Fin r → Ω) → ℝ≥0} {π : Ω} {u : Fin r → Ω} {b : AbsoluteValueExtensionPoint L t} (h : ¬b.1 π < 1)
    (v : Fin r → Ω) : lift_invariant_family ν π u b v = ν b v := by
  simp [lift_invariant_family, h]

theorem weighted_sup_diagonal_inverse (b : Valuation Ω ℝ≥0) {u : Fin r → Ω} (hu : ∀ i, u i ≠ 0) :
    valued_family_condition b (fun v : Fin r → Ω => Finset.univ.sup fun i => b (u i * v i)) (Matrix.diagonal fun i => (u i)⁻¹) := by
  intro a
  have e : ∑ i, a i • (Matrix.diagonal fun i => (u i)⁻¹) i = fun j => a j * (u j)⁻¹ := by
    ext j
    simp [Finset.sum_apply, Matrix.diagonal_apply]
  simp only [e]
  refine Finset.sup_congr rfl fun i _ => ?_
  rw [mul_left_comm, mul_inv_cancel₀ (hu i), mul_one]

theorem span_inverse_diagonal_eq_top {u : Fin r → Ω} (hu : ∀ i, u i ≠ 0) :
    Submodule.span Ω (Set.range (Matrix.diagonal fun i => (u i)⁻¹)) = ⊤ := by
  refine Submodule.eq_top_iff'.2 fun v => ?_
  have e : ∑ i, (v i * u i) • (Matrix.diagonal fun i => (u i)⁻¹) i = v := by
    ext j
    simp [Finset.sum_apply, Matrix.diagonal_apply, hu j]
  rw [← e]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

end is_valuation_independent

open is_valuation_independent

theorem valued_linear_independence_1 : valuation_independence_of_coordinate_frame := by
  intro k transcendence_basis_specialization_step h_loc_1905 L Ω _ _ _ t hB r ν hν κ ε hκ hε
  have exi_136 := k.valuation_matrix_of_block_normal_form hB
  have hI := exi_136.valuation_extension_condition_77
  have hA := exi_136.both
  obtain ⟨s, hs⟩ : ∃ s : Fin r → ℝ, ∀ i, s i = con_101 (Ω := Ω) ν (1 : Matrix (Fin r) (Fin r) Ω) i :=
    ⟨_, fun _ => rfl⟩
  have prime_bound_le : 0 < ε / (r + 1) := by positivity
  obtain ⟨J, blo_104⟩ : ∃ J : ℕ, ∀ i, -s i < J := by
    refine ⟨⌈∑ i, |s i|⌉₊ + 1, fun i => ?_⟩
    have h1 : -s i ≤ ∑ j, |s j| := (neg_le_abs (s i)).trans
      (Finset.single_le_sum (f := fun j => |s j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i))
    push_cast
    linarith [Nat.le_ceil (∑ j, |s j|)]
  choose q tan_101 tangent_size_one_of_height_axioms h_le_892 h_le_5019 using fun i => exists_rational_shift (s i) (ε / (r + 1)) J prime_bound_le (blo_104 i)
  obtain ⟨T, h_loc_17646, hT⟩ := exists_finite_place_control hB exi_136 (identity_valued_family k hB hν κ) J
  have uniformizer_ne_zero_1 : affine_ratio_relations t T ≠ 0 := affine_ratio_relations_ne_zero hB T
  choose u hu using fun i => local_implicit_function_estimate hB (affine_ratio_relations t T) (q i)
  have hu0 : ∀ i, u i ≠ 0 := fun i => ne_zero_of_pow_eq_pow uniformizer_ne_zero_1 (hu i)
  have orbit_height : ∀ b : AbsoluteValueExtensionPoint L t, b.1 (affine_ratio_relations t T) < 1 →
      (valued_family_condition b.1 (ν b) (1 : Matrix (Fin r) (Fin r) Ω) ∧ ∀ i, b.1 (κ i) ≤ 1) ∧
        ∃ c ∈ T, b.1 (t - algebraMap L Ω c) < 1 ∧ b.1 (affine_ratio_relations t T) = b.1 (t - algebraMap L Ω c) := by
    intro b h
    obtain ⟨c, hc, hlt, he, -⟩ := exists_close_constant_of_ratio b T h
    exact ⟨hT c hc b hlt, c, hc, hlt, he⟩
  have hle : lift_invariant_family ν (affine_ratio_relations t T) u ≤ ν := by
    intro b v
    by_cases h : b.1 (affine_ratio_relations t T) < 1
    · have h_loc_1051 := (orbit_height b h).1.1 v
      rw [sum_fiber_eq_sum_sigma] at h_loc_1051
      rw [lift_invariant_family_apply h, h_loc_1051]
      refine Finset.sup_mono_fun fun i _ => ?_
      rw [map_mul]
      exact mul_le_of_le_one_left (by positivity) (root_abs_le_of_coeff_bound (tan_101 i) (tangent_size_one_of_height_axioms i) uniformizer_ne_zero_1 (hu i) h).1
    · rw [lift_invariant_family_eq h]
  have valuation_test_element : is_bounded_subspace (lift_invariant_family ν (affine_ratio_relations t T) u) (⊤ : Submodule Ω (Fin r → Ω)) := by
    obtain ⟨hl, N, r', e, lie_weight_generator, twisted_real_part_cosine_bound, hae⟩ := hν
    obtain ⟨N', hNN, hA', -⟩ := exi_136.level N
      (insert (affine_ratio_relations t T) ((Finset.univ.image fun p : Fin r' × Fin r => e p.1 p.2) ∪ Finset.univ.image u))
    have fix : ∀ (γ : Ω ≃ₐ[N'.1] Ω) (x : Ω), x ∈ N'.1 → γ x = x := fun γ x hx => γ.commutes ⟨x, hx⟩
    refine ⟨fun b => ?_, N', r', e, lie_weight_generator, ?_, ?_⟩
    · by_cases h : b.1 (affine_ratio_relations t T) < 1
      · exact ⟨r, _, span_inverse_diagonal_eq_top hu0, (weighted_sup_diagonal_inverse b.1 hu0).congr fun v _ => (lift_invariant_family_apply h v).symm⟩
      · exact (hl b).congr fun v _ => (lift_invariant_family_eq h v).symm
    · intro γ b b' h_cont_63 a
      have h_loc_4030 : γ (affine_ratio_relations t T) = affine_ratio_relations t T := fix γ _ (hA' _ (Finset.mem_insert_self _ _))
      have transform_polynomial_pair : ∀ i, γ (u i) = u i := fun i => fix γ _ (hA' _ (Finset.mem_insert_of_mem
        (Finset.mem_union_right _ (Finset.mem_image_of_mem u (Finset.mem_univ i)))))
      have gradient_eq_fderiv_sum : ∀ i j, γ (e i j) = e i j := fun i j => fix γ _ (hA' _ (Finset.mem_insert_of_mem
        (Finset.mem_union_left _ (Finset.mem_image_of_mem (fun p : Fin r' × Fin r => e p.1 p.2)
          (Finset.mem_univ (i, j))))))
      have hb : b'.1 (affine_ratio_relations t T) = b.1 (affine_ratio_relations t T) := by rw [h_cont_63, h_loc_4030]
      by_cases h : b.1 (affine_ratio_relations t T) < 1
      · rw [lift_invariant_family_apply h, lift_invariant_family_apply (hb ▸ h)]
        refine Finset.sup_congr rfl fun i _ => ?_
        have key : γ ((∑ j, a j • e j) i) = (∑ j, γ (a j) • e j) i := by
          simp [Finset.sum_apply, map_sum, map_mul, gradient_eq_fderiv_sum]
        rw [h_cont_63, map_mul, transform_polynomial_pair, key]
      · rw [lift_invariant_family_eq h, lift_invariant_family_eq (by rwa [hb])]
        exact twisted_real_part_cosine_bound (eventually_plane_integral_estimate hNN γ) b b' h_cont_63 a
    · obtain ⟨a, ha, hp⟩ := hA _ _ hae (⟨affine_ratio_relations t T, uniformizer_ne_zero_1, fun b hb => hb⟩ : uniform_extension_property fun b : AbsoluteValueExtensionPoint L t => b.1 (affine_ratio_relations t T) = 1)
      refine ⟨a, ha, fun b hb => (hp b hb).1.congr fun v _ => (lift_invariant_family_eq ?_ v).symm⟩
      rw [(hp b hb).2]
      exact lt_irrefl 1
  have exh_100 : finite_shift_set_for_dot_product_bound (lift_invariant_family ν (affine_ratio_relations t T) u) κ := by
    obtain ⟨Z, int_109⟩ := hκ
    refine ⟨Z ∪ T, fun b => ?_⟩
    by_cases h : b.1 (affine_ratio_relations t T) < 1
    · obtain ⟨⟨-, h_le_1469⟩, c, hc, -, he⟩ := orbit_height b h
      refine ⟨c, Finset.mem_union_right _ hc, fun v wed_100 => ?_⟩
      rw [lift_invariant_family_apply h, Finset.sup_le_iff] at wed_100
      rw [dotProduct, Finset.sum_mul]
      refine Valuation.map_sum_le _ fun i _ => ?_
      have h2 := (root_abs_le_of_coeff_bound (tan_101 i) (tangent_size_one_of_height_axioms i) uniformizer_ne_zero_1 (hu i) h).2
      have h_loc_18471 := wed_100 i (Finset.mem_univ i)
      rw [map_mul] at h_loc_18471
      rw [map_mul, map_mul, ← he]
      calc b.1 (κ i) * b.1 (v i) * b.1 (affine_ratio_relations t T) ≤ 1 * b.1 (v i) * b.1 (u i) :=
            mul_le_mul (mul_le_mul_of_nonneg_right (h_le_1469 i) (by positivity)) h2 (by positivity) (by positivity)
        _ = b.1 (u i) * b.1 (v i) := by ring
        _ ≤ 1 := h_loc_18471
    · obtain ⟨c, hc, h_le_1258⟩ := int_109 b
      exact ⟨c, Finset.mem_union_left _ hc, fun v wed_100 => h_le_1258 v (by rwa [lift_invariant_family_eq h] at wed_100)⟩
  obtain ⟨⟨m, hm⟩, -, hdiag⟩ := h_loc_1905 L Ω t hB r ν hν 1 (by simp)
  obtain ⟨-, hsum', h_le_5130⟩ := h_loc_1905 L Ω t hB r (lift_invariant_family ν (affine_ratio_relations t T) u) valuation_test_element 1 (by simp)
  let m₀ : AbsoluteValueExtensionPoint L t → Matrix (Fin r) (Fin r) Ω := fun b => if b.1 (affine_ratio_relations t T) < 1 then 1 else m b
  let m₁ : AbsoluteValueExtensionPoint L t → Matrix (Fin r) (Fin r) Ω := fun b =>
    if b.1 (affine_ratio_relations t T) < 1 then Matrix.diagonal (fun i => (u i)⁻¹) else m b
  have adj_101 : IndicatorDecomposition ν 1 m₀ := by
    intro b
    by_cases h : b.1 (affine_ratio_relations t T) < 1
    · simp only [m₀, h, ite_true, Matrix.mul_one]
      exact ⟨fun i j hij => Matrix.one_apply_ne (ne_of_lt hij), (orbit_height b h).1.1⟩
    · simp only [m₀, h, ite_false]
      exact hm b
  have pol_110 : IndicatorDecomposition (lift_invariant_family ν (affine_ratio_relations t T) u) 1 m₁ := by
    intro b
    by_cases h : b.1 (affine_ratio_relations t T) < 1
    · simp only [m₁, h, ite_true, Matrix.mul_one]
      exact ⟨fun i j hij => Matrix.diagonal_apply_ne _ (ne_of_lt hij),
        (weighted_sup_diagonal_inverse b.1 hu0).congr fun v _ => (lift_invariant_family_apply h v).symm⟩
    · simp only [m₁, h, ite_false]
      exact ⟨(hm b).1, (hm b).2.congr fun v _ => (lift_invariant_family_eq h v).symm⟩
  have admissible_polynomial_family_estimate := transcendence_basis_specialization_step.discriminant_error_condition L Ω t hB
  have hP := exi_136.product (affine_ratio_relations t T) uniformizer_ne_zero_1
  let φ : AbsoluteValueExtensionPoint L t → ℝ := fun b => eta_100 (b.1 (affine_ratio_relations t T)) - T.card * eta_100 (max 1 (b.1 t))
  have h_surj_15 : Isn_100 φ := Isn_100.map₂ hA (fun x y => x - T.card * y) (by simp) hP.1 admissible_polynomial_family_estimate.1
  have h_measurable_34 : mul_volume_ball_le_lintegral_of_circle_average φ = J := by
    have det_eq_weight_two_minor : Isn_100 ((T.card : ℝ) • fun b : AbsoluteValueExtensionPoint L t => eta_100 (max 1 (b.1 t))) :=
      Isn_100.map₂ hA (fun x _ => T.card * x) (by simp) admissible_polynomial_family_estimate.1 admissible_polynomial_family_estimate.1
    have e1 : φ = (fun b => eta_100 (b.1 (affine_ratio_relations t T))) - (T.card : ℝ) • (fun b : AbsoluteValueExtensionPoint L t => eta_100 (max 1 (b.1 t))) := by
      funext b
      simp [φ]
    rw [e1, hI.fg_adjoin_and_is_transcendence_basis hA hP.1 det_eq_weight_two_minor, hI.smul _ _ admissible_polynomial_family_estimate.1, hP.2, admissible_polynomial_family_estimate.2.1, h_loc_17646]
    ring
  have exists_square_parameter_configuration : ∀ i, con_101 (Ω := Ω) (lift_invariant_family ν (affine_ratio_relations t T) u) (1 : Matrix (Fin r) (Fin r) Ω) i = s i + q i * J := by
    intro i
    obtain ⟨-, hs0, hm0⟩ := hdiag m₀ adj_101 i
    obtain ⟨-, -, hm1⟩ := h_le_5130 m₁ pol_110 i
    have hqs : Isn_100 ((q i : ℝ) • φ) := Isn_100.map₂ hA (fun x _ => q i * x) (by simp) h_surj_15 h_surj_15
    have exists_ad_nilpotent_eigenvector_of_row_pairings : (fun b : AbsoluteValueExtensionPoint L t => -eta_100 (b.1 (m₁ b i i))) = (fun b => -eta_100 (b.1 (m₀ b i i))) + (q i : ℝ) • φ := by
      funext b
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, m₀, m₁, φ]
      rw [bounded_lattice_coordinates b T]
      by_cases h : b.1 (affine_ratio_relations t T) < 1
      · simp only [h, ite_true, Matrix.diagonal_apply_eq, Matrix.one_apply_eq, map_one, multiplier_one, map_inv₀, val_102,
          log_weight_rational_power (b := b.1) (tan_101 i) (hu i)]
        ring
      · simp only [h, ite_false]
        ring
    rw [← hm1, exists_ad_nilpotent_eigenvector_of_row_pairings, hI.add _ _ hs0 hqs, hI.smul _ _ h_surj_15, hm0, h_measurable_34, hs]
  refine ⟨lift_invariant_family ν (affine_ratio_relations t T) u, valuation_test_element, hle, exh_100, fun i => ?_, ?_⟩
  · rw [exists_square_parameter_configuration i]
    exact h_le_892 i
  · rw [← hsum']
    simp only [exists_square_parameter_configuration]
    have hr : (r : ℝ) * (ε / (r + 1)) ≤ ε := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith
    calc ∑ i, (s i + q i * J) ≤ ∑ i, (max 0 (s i) + ε / (r + 1)) :=
          Finset.sum_le_sum fun i _ => h_le_5019 i
      _ = ∑ i, max 0 (s i) + r * (ε / (r + 1)) := by
          rw [Finset.sum_add_distrib]
          simp
      _ ≤ ∑ i, max 0 (con_101 (Ω := Ω) ν (1 : Matrix (Fin r) (Fin r) Ω) i) + ε := by
          simp only [hs]
          linarith

end w_arith.ValuedFieldExtensions_5.ValuedSubspaces
