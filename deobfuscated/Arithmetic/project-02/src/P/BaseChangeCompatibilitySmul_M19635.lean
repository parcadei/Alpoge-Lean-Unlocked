module
public import P.WittLiftSubtractionCompatibility_M59692
public import P.ReduceEqOfMem_M42547

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1
namespace valuation_condition_of_theta_locus
open MvPolynomial witt_lift_valuation_extension_criterion

variable {S : SmoothHomogeneousPresentation} {O : ValuationSubring S.E}

private def derivative_bound_coordinate_polynomial (hO : S.iterated_derivative_bound O) (j : Fin S.G.n) (l : Fin (S.r + 1)) :
    MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) O :=
  ∑ α ∈ (S.G.law j l).support, monomial α ⟨algebraMap S.k S.E ((S.G.law j l).coeff α), hO.1 j l α⟩

private theorem map_integral_law (hO : S.iterated_derivative_bound O) (j : Fin S.G.n) (l : Fin (S.r + 1)) :
    map O.subtype (derivative_bound_coordinate_polynomial hO j l) = map (algebraMap S.k S.E) (S.G.law j l) := by
  rw [derivative_bound_coordinate_polynomial, map_sum]
  conv_rhs => rw [(S.G.law j l).as_sum, map_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [map_monomial, map_monomial]
  rfl

private theorem total_degree_reduction_le_1 (hO : S.iterated_derivative_bound O) (j : Fin S.G.n) (l : Fin (S.r + 1)) :
    (map (IsLocalRing.residue O) (derivative_bound_coordinate_polynomial hO j l)).totalDegree ≤ (S.G.law j l).totalDegree := by
  refine (Finset.sup_mono (support_map_subset _ _)).trans ?_
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun α hα => ?_)
  exact (totalDegree_monomial_le _ _).trans (le_totalDegree hα)

private theorem integral_eval_and_reduction (hO : S.iterated_derivative_bound O) (j : Fin S.G.n) (l : Fin (S.r + 1))
    (x : Fin (S.r + 1) ⊕ Fin (S.r + 1) → S.E) (hx : ∀ i, x i ∈ O) :
    aeval x (S.G.law j l) ∈ O ∧
      eval (fun i => reduce O (x i)) (map (IsLocalRing.residue O) (derivative_bound_coordinate_polynomial hO j l)) =
        reduce O (aeval x (S.G.law j l)) := by
  set x' : Fin (S.r + 1) ⊕ Fin (S.r + 1) → O := fun i => ⟨x i, hx i⟩
  have com_102 : aeval x (S.G.law j l) = (eval x' (derivative_bound_coordinate_polynomial hO j l) : S.E) := by
    have h := eval₂_comp_left O.subtype (RingHom.id O) x' (derivative_bound_coordinate_polynomial hO j l)
    rw [RingHom.comp_id] at h
    rw [aeval_def, eval₂_eq_eval_map, ← map_integral_law hO, eval_map]
    exact h.symm
  have h_loc_10644 : (fun i => reduce O (x i)) = IsLocalRing.residue O ∘ x' := funext fun i => reduce_eq_of_mem O (hx i)
  refine ⟨com_102 ▸ (eval x' (derivative_bound_coordinate_polynomial hO j l)).2, ?_⟩
  rw [com_102, reduce_constant_eq_residue, h_loc_10644, eval_map]
  have h := eval₂_comp_left (IsLocalRing.residue O) (RingHom.id O) x' (derivative_bound_coordinate_polynomial hO j l)
  rw [RingHom.comp_id] at h
  exact h.symm

private theorem valuation_one_iff_reduce_ne_zero {a : S.E} (ha : a ∈ O) :
    O.valuation a = 1 ↔ reduce O a ≠ 0 := by
  rw [Ne, reduce_eq_zero_iff O ha, not_lt]
  exact ⟨fun h => h.ge, fun h => le_antisymm ((O.valuation_le_one_iff a).2 ha) h⟩

private theorem valuation_eq_one_of_scaled_coordinate {e : Fin (S.r + 1) → S.E} (he : S.valuation_ring_coordinates O e) (t : S.E)
    (ht : ∀ l, t * e l ∈ O) (l : Fin (S.r + 1)) (hl : O.valuation (t * e l) = 1) : O.valuation t = 1 := by
  obtain ⟨he, o, -, ho⟩ := he
  have h1 : O.valuation t ≤ 1 := by
    have h := (O.valuation_le_one_iff _).2 (ht o)
    rwa [map_mul, ho, mul_one] at h
  refine le_antisymm h1 (not_lt.1 fun h => ?_)
  have h2 : O.valuation (t * e l) < 1 := by
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (he l))) h
  exact h2.ne hl

private theorem valuation_ring_coordinates_unit_smul {e : Fin (S.r + 1) → S.E} (he : S.valuation_ring_coordinates O e) {t : S.E}
    (ht : O.valuation t = 1) : S.valuation_ring_coordinates O (t • e) := by
  obtain ⟨he, o, ho, h_loc_15568⟩ := he
  have h_mem_1748 : t ∈ O := (O.valuation_le_one_iff t).1 ht.le
  refine ⟨fun l => mul_mem h_mem_1748 (he l), o, ho, ?_⟩
  change O.valuation (t * e o) = 1
  rw [map_mul, ht, h_loc_15568, one_mul]

private theorem base_change_compatibility_smul {p : S.G.FieldValuedPoint S.E} {x : Fin (S.r + 1) → S.E} (hx : p.BaseChangeCompatibility x) {t : S.E} (ht : t ≠ 0) :
    p.BaseChangeCompatibility (t • x) := by
  obtain ⟨h0, hp⟩ := hx
  refine ⟨smul_ne_zero ht h0, ?_⟩
  rw [← hp, Projectivization.mk_eq_mk_iff']
  exact ⟨t, rfl⟩

private theorem exists_nonzero_smul_eq {p : S.G.FieldValuedPoint S.E} {x y : Fin (S.r + 1) → S.E} (hx : p.BaseChangeCompatibility x) (hy : p.BaseChangeCompatibility y) :
    ∃ t : S.E, t ≠ 0 ∧ t • x = y := by
  obtain ⟨hx0, hx⟩ := hx
  obtain ⟨hy0, hy⟩ := hy
  obtain ⟨t, ht⟩ := (Projectivization.mk_eq_mk_iff' S.E y x hy0 hx0).1 (hy.trans hx.symm)
  refine ⟨t, fun h => hy0 ?_, ht⟩
  rw [← ht, h, zero_smul]

private theorem reduce_smul {t : S.E} (ht : t ∈ O) {x : Fin (S.r + 1) → S.E} (hx : ∀ l, x l ∈ O) :
    (fun l => reduce O ((t • x) l)) = reduce O t • fun l => reduce O (x l) :=
  funext fun l => integer_coordinate_valuation_bound O ht (hx l)

private theorem sum_elim_reduce (x y : Fin (S.r + 1) → S.E) :
    Sum.elim (fun l => reduce O (x l)) (fun l => reduce O (y l)) = fun i => reduce O (Sum.elim x y i) := by
  funext i
  cases i <;> rfl

theorem exists_congruence_law (S : SmoothHomogeneousPresentation) (O : ValuationSubring S.E) (hO : S.iterated_derivative_bound O)
    (H H₁ : AddSubgroup (S.G.FieldValuedPoint S.E)) (hH : ∀ p, p ∈ H ↔ S.Integral O p)
    (h_loc_20275 : ∀ p ∈ H, ∀ q ∈ H, p - q ∈ H₁ ↔ S.congruent_mod_valuation O p q) :
    ∃ (law : Fin S.G.n → Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) (IsLocalRing.ResidueField O))
      (c : ProjectiveLawRepresentation law (H ⧸ H₁.addSubgroupOf H)), (∀ j l, (law j l).totalDegree ≤ (S.G.law j l).totalDegree) ∧
        ∀ v x, c.Has v x ↔
        ∃ p : H, (p : H ⧸ H₁.addSubgroupOf H) = v ∧ ∃ y, (p : S.G.FieldValuedPoint S.E).BaseChangeCompatibility y ∧ S.valuation_ring_coordinates O y ∧
          x = fun l => reduce O (y l) := by
  have h_loc_16856 : ∀ {a b : Fin (S.r + 1) → S.E}, (∀ l, a l ∈ O) → (∀ l, b l ∈ O) → ∀ i, Sum.elim a b i ∈ O := by
    rintro a b ha hb (i | i)
    exacts [ha i, hb i]
  refine ⟨fun j l => map (IsLocalRing.residue O) (derivative_bound_coordinate_polynomial hO j l),
    { Has := fun v x => ∃ p : H, (p : H ⧸ H₁.addSubgroupOf H) = v ∧ ∃ y, (p : S.G.FieldValuedPoint S.E).BaseChangeCompatibility y ∧
        S.valuation_ring_coordinates O y ∧ x = fun l => reduce O (y l)
      exists_point_of_homogeneous_zero := ?_, ne_zero := ?_, base_change_iff_point_condition := ?_, ext := ?_, complete := ?_, sound := ?_ },
    fun j l => total_degree_reduction_le_1 hO j l, fun v x => Iff.rfl⟩
  · intro v
    obtain ⟨p, rfl⟩ := QuotientAddGroup.mk_surjective v
    obtain ⟨y, hy, hyp⟩ := (hH p).1 p.2
    exact ⟨_, p, rfl, y, hy, hyp, rfl⟩
  · rintro v x ⟨p, -, y, -, ⟨h_mem_1530, o, -, ho⟩, rfl⟩ h
    exact (valuation_one_iff_reduce_ne_zero (h_mem_1530 o)).1 ho (congrFun h o)
  · rintro v x y ⟨p, rfl, a, hpa, ha, rfl⟩
    constructor
    · rintro ⟨q, hq, b, hqb, hb, rfl⟩
      have hpq : S.congruent_mod_valuation O p q := by
        rw [← h_loc_20275 p p.2 q q.2]
        have h := QuotientAddGroup.eq_iff_sub_mem.1 hq.symm
        simpa [AddSubgroup.mem_addSubgroupOf] using h
      obtain ⟨x', y', h_loc_776, h_arg_6088, hx', hxy'⟩ := hpq
      have h_mem_1167 : ∀ l, y' l ∈ O := fun l => by
        have h1 : x' l - y' l ∈ O := (O.valuation_le_one_iff _).1 (hxy' l).le
        simpa using O.sub_mem (hx'.1 l) h1
      have h_loc_10644 : ∀ l, reduce O (x' l) = reduce O (y' l) := fun l =>
        (reduce_eq_iff_valuation_sub_lt_one O (hx'.1 l) (h_mem_1167 l)).2 (hxy' l)
      obtain ⟨t, -, rfl⟩ := exists_nonzero_smul_eq hpa h_loc_776
      obtain ⟨s, -, rfl⟩ := exists_nonzero_smul_eq hqb h_arg_6088
      obtain ⟨o, -, ho⟩ := hx'.2
      have ht : O.valuation t = 1 := valuation_eq_one_of_scaled_coordinate ha t hx'.1 o ho
      have hs : O.valuation s = 1 := valuation_eq_one_of_scaled_coordinate hb s h_mem_1167 o
        ((valuation_one_iff_reduce_ne_zero (h_mem_1167 o)).2
          (h_loc_10644 o ▸ (valuation_one_iff_reduce_ne_zero (hx'.1 o)).1 ho))
      have h_mem_1748 : t ∈ O := (O.valuation_le_one_iff t).1 ht.le
      have h_loc_7349 : s ∈ O := (O.valuation_le_one_iff s).1 hs.le
      have ht' := (valuation_one_iff_reduce_ne_zero h_mem_1748).1 ht
      have hs' := (valuation_one_iff_reduce_ne_zero h_loc_7349).1 hs
      refine ⟨(reduce O s)⁻¹ * reduce O t, mul_ne_zero (inv_ne_zero hs') ht', funext fun l => ?_⟩
      have h := h_loc_10644 l
      change reduce O (t * a l) = reduce O (s * b l) at h
      rw [integer_coordinate_valuation_bound O h_mem_1748 (ha.1 l), integer_coordinate_valuation_bound O h_loc_7349 (hb.1 l)] at h
      change reduce O (b l) = (reduce O s)⁻¹ * reduce O t * reduce O (a l)
      rw [mul_assoc, h, ← mul_assoc, inv_mul_cancel₀ hs', one_mul]
    · rintro ⟨c, hc, rfl⟩
      obtain ⟨u, hu, rfl⟩ := exists_unit_lift_of_residue_ne_zero O hc
      have h_mem_540 : u ∈ O := (O.valuation_le_one_iff u).1 hu.le
      have hu0 : u ≠ 0 := fun h => by rw [h, map_zero] at hu; exact zero_ne_one hu
      exact ⟨p, rfl, u • a, base_change_compatibility_smul hpa hu0, valuation_ring_coordinates_unit_smul ha hu, (reduce_smul h_mem_540 ha.1).symm⟩
  · rintro v w x ⟨p, rfl, a, hpa, ha, rfl⟩ ⟨q, rfl, b, hqb, hb, hab⟩
    rw [QuotientAddGroup.eq_iff_sub_mem, AddSubgroup.mem_addSubgroupOf, AddSubgroup.coe_sub,
      h_loc_20275 p p.2 q q.2]
    exact ⟨a, b, hpa, hqb, ha, fun l => (reduce_eq_iff_valuation_sub_lt_one O (ha.1 l) (hb.1 l)).1 (congrFun hab l)⟩
  · rintro v w x y ⟨p, rfl, a, hpa, ha, rfl⟩ ⟨q, rfl, b, hqb, hb, rfl⟩
    obtain ⟨j, hj, o, -, ho⟩ := hO.2.2 p q a b hpa hqb ha hb
    refine ⟨j, o, ?_⟩
    rw [sum_elim_reduce, (integral_eval_and_reduction hO j o _ (h_loc_16856 ha.1 hb.1)).2]
    exact (valuation_one_iff_reduce_ne_zero (hj o)).1 ho
  · rintro v w x y ⟨p, rfl, a, hpa, ha, rfl⟩ ⟨q, rfl, b, hqb, hb, rfl⟩ j l hjl
    have hmem : ∀ l, aeval (Sum.elim a b) (S.G.law j l) ∈ O := fun l =>
      (integral_eval_and_reduction hO j l _ (h_loc_16856 ha.1 hb.1)).1
    have h_loc_10644 : ∀ l, eval (Sum.elim (fun l => reduce O (a l)) fun l => reduce O (b l))
        (map (IsLocalRing.residue O) (derivative_bound_coordinate_polynomial hO j l)) = reduce O (aeval (Sum.elim a b) (S.G.law j l)) :=
      fun l => by rw [sum_elim_reduce, (integral_eval_and_reduction hO j l _ (h_loc_16856 ha.1 hb.1)).2]
    change eval _ (map (IsLocalRing.residue O) (derivative_bound_coordinate_polynomial hO j l)) ≠ 0 at hjl
    rw [h_loc_10644 l] at hjl
    have wed_100 := (valuation_one_iff_reduce_ne_zero (hmem l)).2 hjl
    have h_loc_8439 : aeval (Sum.elim a b) (S.G.law j l) ≠ 0 := fun h => by
      rw [h, map_zero] at wed_100
      exact zero_ne_one wed_100
    have hpq : ((p : S.G.FieldValuedPoint S.E) - q).BaseChangeCompatibility fun l => aeval (Sum.elim a b) (S.G.law j l) :=
      S.G.sound S.E p.1 q.1 a b hpa hqb j l h_loc_8439
    obtain ⟨e, hpe, he⟩ := (hH _).1 (sub_mem p.2 q.2)
    obtain ⟨t, -, h_loc_7232⟩ := exists_nonzero_smul_eq hpe hpq
    have hz : ∀ l, t * e l = aeval (Sum.elim a b) (S.G.law j l) := fun l => congrFun h_loc_7232 l
    have ht : O.valuation t = 1 := valuation_eq_one_of_scaled_coordinate he t (fun l => (hz l) ▸ hmem l) l ((hz l) ▸ wed_100)
    refine ⟨p - q, QuotientAddGroup.mk_sub _ _ _, _, by rw [AddSubgroup.coe_sub]; exact hpq,
      h_loc_7232 ▸ valuation_ring_coordinates_unit_smul he ht, funext fun l => h_loc_10644 l⟩

end valuation_condition_of_theta_locus
end Corollaries_1.LogCotangent_1
