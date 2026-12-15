module
public import P.NonarchimedeanPlaceBound_M37235
public import P.DerivationAevalEqSum_M91384
public import P.Jump_M35996
public import P.BaseChangeCompatibilitySmul_M19635
public import P.DegreeBoundedSub_M77772
public import P.ExistsFiniteValuationCover_M14317

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1
namespace valuation_condition_of_theta_locus
open Polynomial w_arith.V.EffectiveForm_1 nonzero_polynomial_principle_of_degree_bound witt_lift_valuation_extension_criterion

theorem total_degree_aeval_le {R S σ τ : Type} [CommSemiring R] [CommSemiring S] [Algebra R S]
    {D : ℕ} (f : σ → MvPolynomial τ S) (hf : ∀ i, (f i).totalDegree ≤ D) (p : MvPolynomial σ R) :
    (MvPolynomial.aeval f p).totalDegree ≤ p.totalDegree * D := by
  classical
  conv_lhs => rw [p.as_sum, map_sum]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun d hd => ?_)
  rw [MvPolynomial.aeval_monomial]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  have height_bound_prod : (d.prod fun i k => f i ^ k).totalDegree ≤ (∑ i ∈ d.support, d i) * D :=
    (MvPolynomial.totalDegree_finsetProd _ _).trans ((Finset.sum_le_sum fun i _ =>
      (MvPolynomial.totalDegree_pow _ _).trans (Nat.mul_le_mul_left (d i) (hf i))).trans
        (Finset.sum_mul _ _ _).symm.le)
  have := MvPolynomial.le_totalDegree hd
  simp only [MvPolynomial.algebraMap_apply, MvPolynomial.totalDegree_C, zero_add]
  exact height_bound_prod.trans (Nat.mul_le_mul_right D this)

theorem law_total_degree_le {S : SmoothHomogeneousPresentation} {g : ℕ} {θ : S.k} (h : S.homogeneous_chart_data g θ) (j : Fin S.G.n)
    (l : Fin (S.r + 1)) : (S.G.law j l).totalDegree ≤ g := by
  obtain ⟨_, -, h_loc_11455⟩ := h
  obtain ⟨q, hq, h_loc_8304⟩ := h_loc_11455 j l
  rw [← h_loc_8304]
  refine (total_degree_aeval_le (D := 1) _ (fun o => ?_) q).trans (by simpa using hq.1)
  cases o with
  | none => simp
  | some i => simp

theorem dimension_le_chart_degree {S : SmoothHomogeneousPresentation} {g : ℕ} {θ : S.k} (h : S.homogeneous_chart_data g θ) : S.r + 1 ≤ g := by
  obtain ⟨_, ⟨-, -, -, hr, -⟩, -⟩ := h
  exact hr

theorem theta_locus_growth_bounds {G G' : ℕ → ℕ} (blo_104 : theta_locus_at 1 G G') {g : ℕ} (hg : 2 ≤ g) : G (5 * (g + 2) ^ 2) ≤ G' g := by
  have h1 : 5 * (g + 2) ^ 2 ≤ G g := by
    have h4 : (g + 2) ^ 4 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have hx : 5 ≤ (g + 2) ^ 2 := by nlinarith
    have h5 : 5 * (g + 2) ^ 2 ≤ (g + 2) ^ 4 :=
      calc 5 * (g + 2) ^ 2 ≤ (g + 2) ^ 2 * (g + 2) ^ 2 := Nat.mul_le_mul_right _ hx
        _ = (g + 2) ^ 4 := by ring
    exact h5.trans (h4.trans (blo_104.1.2 g))
  have h2 : G (5 * (g + 2) ^ 2) ≤ G^[2] g := blo_104.1.1 h1
  have h3 : G^[2] g ≤ G^[G^[99] g] g := blo_104.1.iterate_le_size_add_mul (by have := blo_104.1.add_le_iterate_succ_of_le_iterate_2 99 g; omega) le_rfl
  exact h2.trans (h3.trans (blo_104.2 g))

end valuation_condition_of_theta_locus

open Polynomial w_arith.V.EffectiveForm_1 nonzero_polynomial_principle_of_degree_bound witt_lift_valuation_extension_criterion valuation_condition_of_theta_locus in
theorem local_valuation_condition_43 : valuation_condition_of_theta_locus := by
  intro exists_weighted_homogeneous_monic_relation _ hCE h_loc_22470 G G' blo_104 h_loc_6093 S g θ hab O hO q σ hq h_loc_9598 hσ
  obtain ⟨hsize, hΛ, K₀, _, _, _, _, Z, -, -, -, -, int_109⟩ := hab
  obtain ⟨H, H₁, hH, hH₁, h_loc_20275⟩ := h_loc_22470 S O hO
  obtain ⟨law, c, h_le_1473, hc⟩ := exists_congruence_law S O hO H H₁ hH h_loc_20275
  have := is_alg_closed_residue_field_of_valuation O
  have h_mem_537 : ∀ a, a ∈ O → σ a ∈ O := fun a => (hσ.1 a).1
  have h_loc_14 : ∀ a, O.valuation a = 1 → O.valuation (σ a) = 1 := fun a ha => by
    have h_mem_745 : a ∈ O := (O.valuation_le_one_iff a).1 ha.le
    have h2 : O.valuation (a ^ q) = 1 := by rw [map_pow, ha, one_pow]
    refine le_antisymm ((O.valuation_le_one_iff _).2 (h_mem_537 a h_mem_745)) (not_lt.1 fun hlt => ?_)
    have h3 : O.valuation (-(σ a - a ^ q)) < 1 := by rw [Valuation.map_neg]; exact hσ.2 a h_mem_745
    have := Valuation.map_add_lt O.valuation hlt h3
    rw [show σ a + -(σ a - a ^ q) = a ^ q by ring, h2] at this
    exact lt_irrefl _ this
  have h_loc_18716 : ∀ d, O.valuation d < 1 → O.valuation (σ d) < 1 := fun d hd => by
    have h_loc_23334 : d ∈ O := (O.valuation_le_one_iff d).1 hd.le
    have h2 : O.valuation (d ^ q) < 1 := by rw [map_pow]; exact pow_lt_one₀ zero_le hd (by omega)
    have := Valuation.map_add_lt O.valuation (hσ.2 d h_loc_23334) h2
    rwa [sub_add_cancel] at this
  have h_loc_10644 : ∀ a, a ∈ O → reduce O (σ a) = reduce O a ^ q := fun a ha => by
    rw [← filtered_polynomial_aux O ha, reduce_eq_iff_valuation_sub_lt_one O (h_mem_537 a ha) (pow_mem ha q)]
    exact hσ.2 a ha
  have h_loc_20957 : ∀ y, S.valuation_ring_coordinates O y → S.valuation_ring_coordinates O fun l => σ (y l) := fun y hy =>
    ⟨fun l => h_mem_537 _ (hy.1 l), hy.2.choose, hy.2.choose_spec.1, h_loc_14 _ hy.2.choose_spec.2⟩
  have h_mem_644 : ∀ p ∈ H, S.arithmeticAction_1 σ p ∈ H := fun p hp => by
    obtain ⟨y, hy, hyp⟩ := (hH p).1 hp
    exact (hH _).2 ⟨_, S.G.base_change_compatibility_map S.homogeneous (σ : S.E →ₐ[S.k] S.E) hy, h_loc_20957 y hyp⟩
  have h_mem_1215 : ∀ p ∈ H₁, S.arithmeticAction_1 σ p ∈ H₁ := fun p hp => by
    obtain ⟨x, y, hx, hy, hxp, hxy⟩ := (hH₁ p).1 hp
    refine (hH₁ _).2 ⟨_, fun l => σ (y l), S.G.base_change_compatibility_map S.homogeneous (σ : S.E →ₐ[S.k] S.E) hx, ?_, h_loc_20957 x hxp,
      fun l => ?_⟩
    · have := S.G.base_change_compatibility_map S.homogeneous (σ : S.E →ₐ[S.k] S.E) hy
      rwa [map_zero] at this
    · change O.valuation (σ (x l) - σ (y l)) < 1
      rw [← map_sub]
      exact h_loc_18716 _ (hxy l)
  let h_loc_10600 : H →+ H := ((S.arithmeticAction_1 σ).toAddMonoidHom.comp H.subtype).codRestrict H fun p => h_mem_644 p p.2
  have hle : H₁.addSubgroupOf H ≤ (H₁.addSubgroupOf H).comap h_loc_10600 := fun p hp => by
    rw [AddSubgroup.mem_comap, AddSubgroup.mem_addSubgroupOf] at *
    exact h_mem_1215 _ hp
  let π : Module.End ℤ (H ⧸ H₁.addSubgroupOf H) := (QuotientAddGroup.map _ _ h_loc_10600 hle).toIntLinearMap
  have hπ : ∀ v x, c.Has v x → c.Has (π v) fun l => x l ^ q := by
    intro v x wed_100
    obtain ⟨p, rfl, y, hy, hyp, rfl⟩ := (hc v x).1 wed_100
    refine (hc _ _).2 ⟨h_loc_10600 p, rfl, fun l => σ (y l), S.G.base_change_compatibility_map S.homogeneous (σ : S.E →ₐ[S.k] S.E) hy,
      h_loc_20957 y hyp, ?_⟩
    funext l
    exact (h_loc_10644 (y l) (hyp.1 l)).symm
  have hint : ∀ p, p ∈ H := fun p => (hH p).2 (integral_of_empty_locus S hΛ O p)
  have h_loc_16352 := top_subgroup_condition S hCE int_109
  let φ : S.G.FieldValuedPoint S.E →+ H ⧸ H₁.addSubgroupOf H :=
    (QuotientAddGroup.mk' _).comp ((AddMonoidHom.id _).codRestrict H hint)
  have hφ : ∀ p, φ (S.arithmeticAction_1 σ p) = π (φ p) := fun _ => rfl
  let W : AddSubgroup (H ⧸ H₁.addSubgroupOf H) := (AddCommGroup.torsion (S.G.FieldValuedPoint S.E)).map φ
  have h_loc_281 : ∀ v, v ∈ W ↔ ∃ u, IsOfFinAddOrder u ∧ φ u = v := fun v => by
    simp [W, AddSubgroup.mem_map, AddCommGroup.mem_torsion]
  have h_loc_18613 : ∀ m : ℕ, m ≠ 0 → ∀ w ∈ W, ∃ w' ∈ W, m • w' = w := by
    intro m hm w hw
    obtain ⟨u, hu, rfl⟩ := (h_loc_281 w).1 hw
    obtain ⟨t, -, hmt⟩ := h_loc_16352 m hm u (AddSubgroup.mem_top u)
    have h_loc_16547 : IsOfFinAddOrder t := by
      obtain ⟨N, hN, h_le_634⟩ := (isOfFinAddOrder_iff_nsmul_eq_zero).1 hu
      refine (isOfFinAddOrder_iff_nsmul_eq_zero).2 ⟨N * m, Nat.mul_pos hN (Nat.pos_of_ne_zero hm), ?_⟩
      rw [mul_nsmul', hmt, h_le_634]
    exact ⟨φ t, (h_loc_281 _).2 ⟨t, h_loc_16547, rfl⟩, by rw [← map_nsmul, hmt]⟩
  have h_loc_8492 : ∀ w ∈ W, π w ∈ W := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := (h_loc_281 w).1 hw
    obtain ⟨N, hN, h_le_634⟩ := (isOfFinAddOrder_iff_nsmul_eq_zero).1 hu
    refine (h_loc_281 _).2 ⟨S.arithmeticAction_1 σ u, (isOfFinAddOrder_iff_nsmul_eq_zero).2 ⟨N, hN, ?_⟩, hφ u⟩
    rw [← map_nsmul, h_le_634, map_zero]
  let s : Module.End ℤ W :=
    ((π.toAddMonoidHom.comp W.subtype).codRestrict W fun w => h_loc_8492 w w.2).toIntLinearMap
  have h_loc_17456 : add_subgroup_condition (⊤ : AddSubgroup W) := fun m hm w _ => by
    obtain ⟨w', hw', h⟩ := h_loc_18613 m hm w w.2
    exact ⟨⟨w', hw'⟩, AddSubgroup.mem_top _, Subtype.ext h⟩
  have h_loc_19791 : ∀ w : W, IsOfFinAddOrder w := fun w => by
    obtain ⟨u, hu, hw⟩ := (h_loc_281 w).1 w.2
    obtain ⟨N, hN, h_le_634⟩ := (isOfFinAddOrder_iff_nsmul_eq_zero).1 hu
    refine (isOfFinAddOrder_iff_nsmul_eq_zero).2 ⟨N, hN, Subtype.ext ?_⟩
    rw [AddSubgroup.coe_nsmul, ← hw, ← map_nsmul, h_le_634, map_zero, AddSubgroup.coe_zero]
  obtain ⟨C, hC⟩ := torsion_cardinality_bound c exists_weighted_homogeneous_monic_relation W h_loc_18613
  have hg : 2 ≤ g := hq.trans h_loc_9598
  have hL : polynomial_law_degree law ≤ g :=
    Finset.sup_le fun p _ => (h_le_1473 p.1 p.2).trans (law_total_degree_le hsize _ _)
  have hr := dimension_le_chart_degree hsize
  have hgg : g ≤ 5 * (g + 2) ^ 2 := by nlinarith
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : 4 * (polynomial_law_degree law + 2) * (S.r + 1) ≤ 5 * (g + 2) ^ 2 := by
    have h1 : 4 * (polynomial_law_degree law + 2) * (S.r + 1) ≤ 4 * (g + 2) * g :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 4 (by omega)) (by omega)
    exact h1.trans (by nlinarith)
  obtain ⟨Φ, hΦ, hΦs, h_cont_111⟩ := h_loc_6093 (5 * (g + 2) ^ 2) (IsLocalRing.ResidueField O) S.r S.G.n law _ c q π hq
    (by nlinarith) (fun j l => (h_le_1473 j l).trans ((law_total_degree_le hsize j l).trans hgg)) hπ W s W.subtype
    (fun _ => rfl) h_loc_17456 h_loc_19791 (fun m hm => (hC m hm).1)
    ⟨C, fun m hm => (hC m hm).2.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.pos_of_ne_zero hm) parabolic_lie_automorphism_exp_of_nilpotent_ad))⟩
  have hb := theta_locus_growth_bounds blo_104 hg
  refine ⟨Φ, hΦ, ⟨hΦs.1.trans hb, fun i => (hΦs.2 i).trans hb⟩, fun u hu => ?_⟩
  have h0 := h_cont_111 ⟨φ u, (h_loc_281 _).2 ⟨u, hu, rfl⟩⟩
  have is_unit_of_matrix_base_change := derivation_aeval_eq_sum φ (S.arithmeticAction_1 σ) π hφ Φ u
  change aeval π Φ (φ u) = 0 at h0
  rw [← is_unit_of_matrix_base_change] at h0
  change ((⟨_, hint _⟩ : H) : H ⧸ H₁.addSubgroupOf H) = 0 at h0
  rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf] at h0
  exact (hH₁ _).1 h0

end Corollaries_1.LogCotangent_1
