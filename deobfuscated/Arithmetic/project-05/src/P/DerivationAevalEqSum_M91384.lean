module
public import P.OneMatrixAction_M60378
public import P.WittLiftSubtractionCompatibility_M59692
public import P.IsAlgClosedResidueFieldOfValuation_M35538
public import P.BaseChangeCompatibilitySmul_M34903

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1
namespace witt_lift_valuation_extension_criterion
open Polynomial

theorem derivation_aeval_eq_sum {M N : Type} [AddCommGroup M] [AddCommGroup N] (g : M →+ N) (A : Module.End ℤ M)
    (B : Module.End ℤ N) (h : ∀ m, g (A m) = B (g m)) (P : ℤ[X]) (m : M) :
    g (aeval A P m) = aeval B P (g m) := by
  have ten_101 : ∀ (k : ℕ) (m : M), g ((A ^ k) m) = (B ^ k) (g m) := by
    intro k
    induction k with
    | zero => intro m; rfl
    | succ k ih =>
      intro m
      rw [pow_succ, Module.End.mul_apply, ih, h, ← Module.End.mul_apply, ← pow_succ]
  induction P using Polynomial.induction_on' generalizing m with
  | add P Q hP hQ => simp only [map_add, LinearMap.add_apply, hP, hQ]
  | monomial k a =>
    simp only [aeval_monomial, Module.End.mul_apply, Module.algebraMap_end_apply, map_zsmul, ten_101]

theorem valuation_extension_criterion_holds : witt_lift_valuation_extension_criterion := by
  intro h_mem_1883 hCE h_loc_22470 h_loc_6093 S O hO h_loc_13670 q σ hq hσ
  obtain ⟨H, H₁, hH, hH₁, h_loc_20275⟩ := h_loc_22470 S O hO
  obtain ⟨law, c, hc⟩ := exists_quotient_law_of_valuation_congruence S O hO H H₁ hH h_loc_20275
  haveI := is_alg_closed_residue_field_of_valuation O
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
    have h2 : O.valuation (d ^ q) < 1 := by rw [map_pow]; exact pow_lt_one₀ zero_le' hd (by omega)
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
    · show O.valuation (σ (x l) - σ (y l)) < 1
      rw [← map_sub]
      exact h_loc_18716 _ (hxy l)
  let h_loc_10600 : H →+ H := ((S.arithmeticAction_1 σ).toAddMonoidHom.comp H.subtype).codRestrict H fun p => h_mem_644 p p.2
  let Hσ : Module.End ℤ H := h_loc_10600.toIntLinearMap
  have hle : H₁.addSubgroupOf H ≤ (H₁.addSubgroupOf H).comap h_loc_10600 := fun p hp => by
    rw [AddSubgroup.mem_comap, AddSubgroup.mem_addSubgroupOf] at *
    exact h_mem_1215 _ hp
  let π : Module.End ℤ (H ⧸ H₁.addSubgroupOf H) := (QuotientAddGroup.map _ _ h_loc_10600 hle).toIntLinearMap
  have hπ : ∀ v x, c.Has v x → c.Has (π v) fun l => x l ^ q := by
    intro v x wed_100
    obtain ⟨p, rfl, y, hy, hyp, rfl⟩ := (hc v x).1 wed_100
    refine (hc _ _).2 ⟨Hσ p, rfl, fun l => σ (y l), S.G.base_change_compatibility_map S.homogeneous (σ : S.E →ₐ[S.k] S.E) hy,
      h_loc_20957 y hyp, ?_⟩
    funext l
    exact (h_loc_10644 (y l) (hyp.1 l)).symm
  obtain ⟨H₀, hcomp⟩ := hCE S ⊤ fun _ _ => AddSubgroup.mem_top _
  obtain ⟨n, form_nonneg_of_mem, hn⟩ := SmoothHomogeneousPresentation.point_subgroup_condition.exists_smul_mem_bounded_closure S hcomp
  have height_ratio_le : add_subgroup_condition H₀ := hcomp.2.2.1
  let W : AddSubgroup (S.G.FieldValuedPoint S.E) := (AddCommGroup.torsion (S.G.FieldValuedPoint S.E)).map (nsmulAddMonoidHom n)
  have h_loc_281 : ∀ w, w ∈ W ↔ ∃ u, IsOfFinAddOrder u ∧ n • u = w := fun w => by
    simp [W, AddSubgroup.mem_map, AddCommGroup.mem_torsion]
  have h_mem_122 : ∀ w ∈ W, IsOfFinAddOrder w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := (h_loc_281 w).1 hw
    exact hu.nsmul
  have h_le_6042 : W ≤ H := fun w hw => (hH w).2 (h_loc_13670 w (h_mem_122 w hw))
  have h_loc_12284 : ∀ w ∈ W, S.arithmeticAction_1 σ w ∈ W := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := (h_loc_281 w).1 hw
    obtain ⟨N, hN, h_le_634⟩ := (isOfFinAddOrder_iff_nsmul_eq_zero).1 hu
    refine (h_loc_281 _).2 ⟨S.arithmeticAction_1 σ u, (isOfFinAddOrder_iff_nsmul_eq_zero).2 ⟨N, hN, ?_⟩, (map_nsmul _ _ _).symm⟩
    rw [← map_nsmul, h_le_634, map_zero]
  let s : Module.End ℤ W :=
    (((S.arithmeticAction_1 σ).toAddMonoidHom.comp W.subtype).codRestrict W fun w => h_loc_12284 w w.2).toIntLinearMap
  let f : W →+ (H ⧸ H₁.addSubgroupOf H) := (QuotientAddGroup.mk' _).comp (AddSubgroup.inclusion h_le_6042)
  have pairing_sub_left : ∀ w, f (s w) = π (f w) := fun w => rfl
  have h_loc_18613 : add_subgroup_condition (⊤ : AddSubgroup W) := by
    intro m hm w _
    obtain ⟨u, hu, hw⟩ := (h_loc_281 w).1 w.2
    obtain ⟨t, -, hmt⟩ := height_ratio_le (m * n) (mul_ne_zero hm form_nonneg_of_mem) (n • u) (hn u (AddSubgroup.mem_top u))
    have h_loc_16547 : IsOfFinAddOrder t := by
      obtain ⟨N, hN, h_le_634⟩ := (isOfFinAddOrder_iff_nsmul_eq_zero).1 hu
      refine (isOfFinAddOrder_iff_nsmul_eq_zero).2 ⟨N * (m * n), Nat.mul_pos hN
        (Nat.mul_pos (Nat.pos_of_ne_zero hm) (Nat.pos_of_ne_zero form_nonneg_of_mem)), ?_⟩
      calc (N * (m * n)) • t = N • ((m * n) • t) := (smul_smul _ _ _).symm
        _ = N • (n • u) := by rw [hmt]
        _ = n • (N • u) := smul_comm _ _ _
        _ = 0 := by rw [h_le_634, smul_zero]
    refine ⟨⟨n • t, (h_loc_281 _).2 ⟨t, h_loc_16547, rfl⟩⟩, AddSubgroup.mem_top _, Subtype.ext ?_⟩
    change m • n • t = (w : S.G.FieldValuedPoint S.E)
    rw [smul_smul, hmt, hw]
  have h_loc_19791 : ∀ w : W, IsOfFinAddOrder w := fun w => by
    obtain ⟨N, hN, h_le_1960⟩ := (isOfFinAddOrder_iff_nsmul_eq_zero).1 (h_mem_122 w w.2)
    exact (isOfFinAddOrder_iff_nsmul_eq_zero).2 ⟨N, hN, Subtype.ext h_le_1960⟩
  have h_loc_19067 : ∀ m : ℕ, m ≠ 0 → {w : W | m • w = 0}.Finite := fun m hm =>
    ((h_mem_1883 S m hm).preimage Subtype.val_injective.injOn).subset fun w hw => congrArg Subtype.val hw
  obtain ⟨F₀, hF₀, h_arg_10606⟩ := h_loc_6093 (IsLocalRing.ResidueField O) S.r S.G.n law (H ⧸ H₁.addSubgroupOf H) c q π hq hπ
    W s f pairing_sub_left h_loc_18613 h_loc_19791 h_loc_19067
  refine ⟨C (n : ℤ) * F₀, fun j hj => ?_, fun u hu => ?_⟩
  · obtain ⟨a, b, R, hR, hab⟩ := hF₀ j hj
    refine ⟨a, C (n : ℤ) * b, n * R, mul_ne_zero (by exact_mod_cast form_nonneg_of_mem) hR, ?_⟩
    rw [C_mul, ← hab]
    ring
  · have hw : n • u ∈ W := (h_loc_281 _).2 ⟨u, hu, rfl⟩
    let P : H := ⟨n • u, h_le_6042 hw⟩
    have hsub := derivation_aeval_eq_sum H.subtype Hσ (S.arithmeticAction_1 σ) (fun _ => rfl) F₀ P
    have uniform_intermediate_valuation_condition_1 := derivation_aeval_eq_sum (QuotientAddGroup.mk' (H₁.addSubgroupOf H)) Hσ π (fun _ => rfl) F₀ P
    have h0 : QuotientAddGroup.mk' (H₁.addSubgroupOf H) (aeval Hσ F₀ P) = 0 := by
      rw [uniform_intermediate_valuation_condition_1]
      exact h_arg_10606 ⟨n • u, hw⟩
    rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf] at h0
    have key : aeval (S.arithmeticAction_1 σ) (C (n : ℤ) * F₀) u = aeval (S.arithmeticAction_1 σ) F₀ (n • u) := by
      rw [map_mul, aeval_C, Module.End.mul_apply, Module.algebraMap_end_apply, map_nsmul, natCast_zsmul]
    rw [key]
    have := (hH₁ _).1 h0
    rw [AddSubgroup.coe_subtype] at hsub
    rw [hsub] at this
    exact this

end witt_lift_valuation_extension_criterion
end Corollaries_1.LogCotangent_1
