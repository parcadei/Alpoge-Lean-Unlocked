module
public import P.NumberFieldCoordinateConditions_M89084

@[expose] public section

namespace w_arith.Deduction_1.RationalValues_1
namespace has_independent_columns
open Polynomial

variable {M : Type} [Field M] [CharZero M]

theorem binary_eval_eq_map_eval {A : Type} [CommRing A] [Algebra ℚ A] (u v : A) (F : BinaryPolynomial_1) :
    aevalAeval u v F = (F.map (aeval (R := ℚ) u).toRingHom).eval v := by
  induction F using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, Polynomial.map_add, eval_add, hp, hq]
  | monomial n c => simp

theorem map_103 {A B : Type} [CommRing A] [CommRing B] [Algebra ℚ A] [Algebra ℚ B]
    (f : A →ₐ[ℚ] B) (u v : A) (F : BinaryPolynomial_1) : f (aevalAeval u v F) = aevalAeval (f u) (f v) F := by
  induction F using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | monomial n c => simp [Polynomial.aeval_algHom_apply]

theorem derivation_eq_zero_of_vanish_on_generators (D : Derivation ℚ M M) {b : M} (hb : IsAlgebraic ℚ b) : D b = 0 := by
  have hi := hb.isIntegral
  have hsep : (minpoly ℚ b).Separable := (minpoly.irreducible hi).separable
  have h := D.map_aeval (minpoly ℚ b) b
  rw [minpoly.aeval, map_zero] at h
  exact (smul_eq_zero.mp h.symm).resolve_left (hsep.aeval_derivative_ne_zero (minpoly.aeval ℚ b))

theorem coeff_derivative_inner (F : BinaryPolynomial_1) (n : ℕ) : (deriv_coordinate_ratio F).coeff n = derivative (F.coeff n) := by
  rw [deriv_coordinate_ratio, finsetSum_coeff]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · simp [notMem_support_iff.mp h]

theorem deriv_coordinate_ratio_add (F G : BinaryPolynomial_1) : deriv_coordinate_ratio (F + G) = deriv_coordinate_ratio F + deriv_coordinate_ratio G := by
  ext1 n; simp [coeff_derivative_inner]

theorem deriv_coordinate_ratio_monomial (n : ℕ) (c : ℚ[X]) : deriv_coordinate_ratio (monomial n c) = monomial n (derivative c) := by
  ext1 m; simp only [coeff_derivative_inner, coeff_monomial]; split_ifs <;> simp

theorem deriv_aeval_aeval (D : Derivation ℚ M M) (u v : M) (F : BinaryPolynomial_1) :
    D (aevalAeval u v F) = aevalAeval u v (deriv_coordinate_ratio F) * D u + aevalAeval u v (derivative F) * D v := by
  induction F using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, deriv_coordinate_ratio_add, hp, hq]; ring
  | monomial n c =>
    rw [deriv_coordinate_ratio_monomial, binary_eval_eq_map_eval, binary_eval_eq_map_eval, binary_eval_eq_map_eval]
    simp [derivative_monomial, D.leibniz, D.leibniz_pow, D.map_aeval]
    ring

theorem mem_valuation_subring_of_generators {O : ValuationSubring M} {g : M[X]} (hm : g.Monic) (hc : ∀ n, g.coeff n ∈ O)
    {z : M} (hz : g.eval z = 0) : z ∈ O := by
  by_cases hn : g.natDegree = 0
  · rw [hm.natDegree_eq_zero.mp hn, eval_one] at hz
    exact absurd hz one_ne_zero
  rw [← O.valuation_le_one_iff]
  by_contra hf
  push Not at hf
  rw [eval_eq_sum_range, Finset.sum_range_succ, hm.coeff_natDegree, one_mul,
    add_eq_zero_iff_eq_neg] at hz
  apply_fun O.valuation at hz
  rw [Valuation.map_neg, map_pow] at hz
  refine ne_of_lt ?_ hz
  refine O.valuation.map_sum_lt (pow_ne_zero _ (hf.trans' zero_lt_one).ne') fun i hi => ?_
  rw [map_mul, map_pow]
  exact mul_lt_of_le_one_of_lt ((O.valuation_le_one_iff _).mpr (hc i))
    (pow_lt_pow_right₀ hf (Finset.mem_range.mp hi))


section Val
variable (O : ValuationSubring M)

omit [CharZero M] in
theorem valuation_mul_lt_one_of_mem_2 {u w : M} (hu : u ∈ O) (hw : O.valuation w < 1) : O.valuation (u * w) < 1 := by
  rw [map_mul]
  exact mul_lt_of_le_one_of_lt ((O.valuation_le_one_iff _).mpr hu) hw

theorem val_rat_cast (hQ : ∀ q : ℚ, (q : M) ∈ O) {q : ℚ} (hq : q ≠ 0) : O.valuation (q : M) = 1 := by
  have hu : IsUnit (⟨q, hQ q⟩ : O) :=
    isUnit_iff_exists_inv.mpr ⟨(⟨(q⁻¹ : ℚ), hQ _⟩ : O), Subtype.ext (by simp [hq])⟩
  exact (O.valuation_eq_one_iff _).mp hu

def rational_valuation_subalgebra (hQ : ∀ q : ℚ, (q : M) ∈ O) : Subalgebra ℚ M :=
  { O.toSubring with algebraMap_mem' := fun q => by simpa using hQ q }

theorem binary_eval_mem_valuation_ring (hQ : ∀ q : ℚ, (q : M) ∈ O) {u v : M} (hu : u ∈ O) (wed_100 : v ∈ O) (F : BinaryPolynomial_1) :
    aevalAeval u v F ∈ O := by
  have h := map_103 (rational_valuation_subalgebra O hQ).val (⟨u, hu⟩ : rational_valuation_subalgebra O hQ) ⟨v, wed_100⟩ F
  simp only [Subalgebra.coe_val] at h
  rw [← h]
  exact (aevalAeval (⟨u, hu⟩ : rational_valuation_subalgebra O hQ) ⟨v, wed_100⟩ F).2

theorem valuation_aeval_sub_lt_one (hQ : ∀ q : ℚ, (q : M) ∈ O) {a b c : M} (ha : a ∈ O) (hb : b ∈ O) (hc : c ∈ O)
    (hab : O.valuation (a - b) < 1) (F : BinaryPolynomial_1) :
    O.valuation (aevalAeval a c F - aevalAeval b c F) < 1 := by
  obtain ⟨k, hk⟩ : ((⟨a, ha⟩ : rational_valuation_subalgebra O hQ) - ⟨b, hb⟩) ∣
      aevalAeval (⟨a, ha⟩ : rational_valuation_subalgebra O hQ) ⟨c, hc⟩ F - aevalAeval ⟨b, hb⟩ ⟨c, hc⟩ F := by
    rw [← Bivariate.aevalAeval_swap (⟨c, hc⟩ : rational_valuation_subalgebra O hQ) ⟨a, ha⟩ F,
      ← Bivariate.aevalAeval_swap (⟨c, hc⟩ : rational_valuation_subalgebra O hQ) ⟨b, hb⟩ F, binary_eval_eq_map_eval,
      binary_eval_eq_map_eval]
    exact sub_dvd_eval_sub (⟨a, ha⟩ : rational_valuation_subalgebra O hQ) ⟨b, hb⟩ _
  have h := congrArg (⇑(rational_valuation_subalgebra O hQ).val) hk
  simp only [map_sub, map_mul, map_103, Subalgebra.coe_val] at h
  rw [h, mul_comm]
  exact valuation_mul_lt_one_of_mem_2 O k.2 hab

theorem weighted_support_bound [IsAlgClosed M] (h : (algebraicClosure ℚ M)[X]) (hm : h.Monic) (w : M)
    (hw : O.valuation ((h.map (algebraMap (algebraicClosure ℚ M) M)).eval w) < 1) :
    ∃ b : M, IsAlgebraic ℚ b ∧ O.valuation (w - b) < 1 := by
  have : IsAlgClosed (algebraicClosure ℚ M) := IsAlgClosure.isAlgClosed ℚ
  rw [(IsAlgClosed.splits h).eq_prod_roots_of_monic hm, Polynomial.map_multiset_prod,
    eval_multiset_prod, Multiset.map_map, Multiset.map_map, map_multiset_prod,
    Multiset.map_map] at hw
  by_contra eva_108
  push Not at eva_108
  refine not_le.mpr hw (Multiset.one_le_prod_of_one_le fun t ht => ?_)
  obtain ⟨r, -, rfl⟩ := Multiset.mem_map.mp ht
  simpa using eva_108 _ (mem_algebraicClosure_iff.mp r.2)

end Val

section Pos
variable (P : GaloisEquivariantPlaneData M) (O : ValuationSubring M)

theorem point_family_bound_zero : P.point_family_bound O 0 :=
  ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, fun i => i.elim0, by simp⟩

theorem point_family_bound_add {φ ψ : M} (h₁ : P.point_family_bound O φ) (h₂ : P.point_family_bound O ψ) :
    P.point_family_bound O (φ + ψ) := by
  obtain ⟨n, c, u, v, hc, rfl⟩ := h₁
  obtain ⟨m, c', u', v', hc', rfl⟩ := h₂
  refine ⟨n + m, Fin.append c c', Fin.append u u', Fin.append v v', fun i => ?_, ?_⟩
  · exact Fin.addCases (fun i => by simpa using hc i) (fun i => by simpa using hc' i) i
  · simp [Fin.sum_univ_add]

theorem point_family_bound_derivative_ratio {c u v : M} (hc : O.valuation c < 1) :
    P.point_family_bound O (c * (P.exists_section_derivative_matrix u v / (u * v))) :=
  ⟨1, fun _ => c, fun _ => u, fun _ => v, fun _ => hc, by simp⟩

theorem point_family_bound_sum {ι : Type} (s : Finset ι) (f : ι → M) (h : ∀ i ∈ s, P.point_family_bound O (f i)) :
    P.point_family_bound O (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using point_family_bound_zero P O
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact point_family_bound_add P O (h a (by simp)) (ih fun i hi => h i (by simp [hi]))

end Pos

theorem eval_div_eq_sum_over_roots [IsAlgClosed M] [DecidableEq M] {g a : M[X]} (hm : g.Monic)
    (hs : g.Separable)
    (ha : a.degree < g.natDegree) {y : M} (hy : g.eval y ≠ 0) :
    a.eval y / g.eval y = ∑ ρ ∈ g.roots.toFinset, a.eval ρ / (derivative g).eval ρ / (y - ρ) := by
  classical
  have hnd : g.roots.Nodup := nodup_roots hs
  have h_loc_3722 : Lagrange.nodal g.roots.toFinset id = g := by
    rw [Lagrange.nodal]
    conv_rhs =>
      rw [← prod_multiset_X_sub_C_of_monic_of_roots_card_eq hm IsAlgClosed.card_roots_eq_natDegree]
    rw [Finset.prod_eq_multiset_prod, Multiset.toFinset_val, hnd.dedup]
    rfl
  have hcard : g.roots.toFinset.card = g.natDegree := by
    rw [Multiset.toFinset_card_of_nodup hnd, IsAlgClosed.card_roots_eq_natDegree]
  have h_lt_1033 : ∀ ρ ∈ g.roots.toFinset, y ≠ id ρ := by
    intro ρ hρ h
    apply hy
    rw [h]
    exact (mem_roots hm.ne_zero).mp (Multiset.mem_toFinset.mp hρ)
  have key := Lagrange.eval_interpolate_not_at_node (fun ρ => a.eval (id ρ)) h_lt_1033
  rw [← Lagrange.eq_interpolate (Set.injOn_id _) (by rwa [hcard]), h_loc_3722] at key
  rw [key, mul_div_cancel_left₀ _ hy]
  refine Finset.sum_congr rfl fun ρ hρ => ?_
  rw [Lagrange.nodalWeight_eq_eval_nodal_erase_inv,
    ← Lagrange.eval_nodal_derivative_eval_node_eq hρ, h_loc_3722]
  simp only [id]
  ring

theorem presentation_relations_force_vanishing (hS : Isn_100) : polynomial_direction_condition_2 := by
  classical
  intro M _ _ _ P O G A hG eval2_smul_of_is_homogeneous hadj hQ hme_109
  obtain ⟨h_arg_3131, h_arg_3880, h_arg_8063, h_ne_zero_1029⟩ := P.dual
  set g : M[X] := G.map (aeval (R := ℚ) P.x).toRingHom with hg
  set a : M[X] := A.map (aeval (R := ℚ) P.x).toRingHom with ha
  have exi_115 : ∀ (u : M) (F : BinaryPolynomial_1),
      aevalAeval P.x u F = (F.map (aeval (R := ℚ) P.x).toRingHom).eval u :=
    fun u F => binary_eval_eq_map_eval _ _ _
  have hxt : ∀ w : ℚ[X], w ≠ 0 → aeval P.x w ≠ 0 := fun w hw h0 => by
    have h := derivation_eq_zero_of_vanish_on_generators P.D₁ ⟨w, hw, h0⟩
    rw [h_arg_3131] at h
    exact one_ne_zero h
  have hgm : g.Monic := hG.map _
  obtain ⟨w, p, q, hw, hpq⟩ := hS G hG eval2_smul_of_is_homogeneous
  have hsep : g.Separable := by
    have h : p.map (aeval (R := ℚ) P.x).toRingHom * g + q.map (aeval (R := ℚ) P.x).toRingHom *
        derivative g = C (aeval P.x w) := by
      have h0 := congrArg (Polynomial.map (aeval (R := ℚ) P.x).toRingHom) hpq
      rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C,
        ← derivative_map,
        ← hg] at h0
      exact h0
    refine ⟨C (aeval P.x w)⁻¹ * p.map (aeval (R := ℚ) P.x).toRingHom,
      C (aeval P.x w)⁻¹ * q.map (aeval (R := ℚ) P.x).toRingHom, ?_⟩
    rw [mul_assoc, mul_assoc, ← mul_add, h, ← C_mul, inv_mul_cancel₀ (hxt w hw), C_1]
  have h_loc_19712 : ∀ ρ : M, aevalAeval P.x ρ (derivative G) = (derivative g).eval ρ := fun ρ => by
    rw [exi_115, hg, derivative_map]
  have scaled_root_bound : ∀ ρ : M, g.eval ρ = 0 → aevalAeval P.x ρ G = 0 ∧ (derivative g).eval ρ ≠ 0 ∧
      P.D₂ ρ = 0 ∧ aevalAeval P.x ρ (deriv_coordinate_ratio G) + (derivative g).eval ρ * P.D₁ ρ = 0 := by
    intro ρ hρ
    have hne_106 : aevalAeval P.x ρ G = 0 := (exi_115 ρ G).trans hρ
    have hd : (derivative g).eval ρ ≠ 0 := by
      simpa using hsep.aeval_derivative_ne_zero (x := ρ) (by simpa using hρ)
    have h1 := deriv_aeval_aeval P.D₁ P.x ρ G
    have h2 := deriv_aeval_aeval P.D₂ P.x ρ G
    rw [hne_106, map_zero, h_arg_3131, mul_one, h_loc_19712] at h1
    rw [hne_106, map_zero, h_arg_8063, mul_zero, zero_add, h_loc_19712] at h2
    exact ⟨hne_106, hd, (mul_eq_zero.mp h2.symm).resolve_left hd, h1.symm⟩
  have hy : g.eval P.y ≠ 0 := fun h => by
    have h2 := (scaled_root_bound _ h).2.2.1
    rw [h_ne_zero_1029] at h2
    exact one_ne_zero h2
  have exists_weighted_homogeneous_monic_relation : a.degree < g.natDegree := by
    rw [hG.natDegree_map]
    calc a.degree ≤ a.natDegree := degree_le_natDegree
      _ ≤ A.natDegree := by exact_mod_cast natDegree_map_le
      _ < G.natDegree := by exact_mod_cast hadj.1
  change P.point_family_bound O (aevalAeval P.x P.y A / aevalAeval P.x P.y G)
  rw [exi_115, exi_115, ← ha, ← hg, eval_div_eq_sum_over_roots hgm hsep exists_weighted_homogeneous_monic_relation hy]
  refine point_family_bound_sum P O _ _ fun ρ hρ => ?_
  have h_lt_505 : g.eval ρ = 0 := (mem_roots hgm.ne_zero).mp (Multiset.mem_toFinset.mp hρ)
  obtain ⟨hne_106, hd, h_arg_14817, himp⟩ := scaled_root_bound ρ h_lt_505
  have h_lt_1033 : P.y - ρ ≠ 0 := fun h => by
    rw [sub_eq_zero.mp h, h_arg_14817] at h_ne_zero_1029
    exact zero_ne_one h_ne_zero_1029
  have h_loc_21011 : aevalAeval P.x ρ A = a.eval ρ := by rw [exi_115, ha]
  by_cases hx : P.x ∉ O
  · have hx0 : P.x ≠ 0 := fun h => hx (h ▸ O.zero_mem)
    have hc := hadj.2 M O P.x ρ hQ hx hne_106
    rw [h_loc_21011, h_loc_19712] at hc
    have hj : P.exists_section_derivative_matrix P.x (P.y - ρ) = 1 := by simp [GaloisEquivariantPlaneData.exists_section_derivative_matrix, h_arg_3131, h_arg_8063, h_ne_zero_1029, h_arg_14817]
    convert point_family_bound_derivative_ratio P O hc using 1
    rw [hj]
    field_simp
  push Not at hx
  have exists_mvpolynomial_of_bivariate : ∀ c : ℚ[X], aeval P.x c ∈ O := fun c => by
    simpa using binary_eval_mem_valuation_ring O hQ hx hx (C c)
  obtain ⟨n, hn, h_loc_21870⟩ : ∃ n : ℚ[X], n ≠ 0 ∧ O.valuation (aeval P.x n) ≠ 1 := by
    simpa [IndependentTriple] using hme_109
  have hlt : O.valuation (aeval P.x n) < 1 :=
    lt_of_le_of_ne ((O.valuation_le_one_iff _).mpr (exists_mvpolynomial_of_bivariate n)) h_loc_21870
  obtain ⟨α, hα, h_analytic_1⟩ := weighted_support_bound O
    ((n * C n.leadingCoeff⁻¹).map (algebraMap ℚ (algebraicClosure ℚ M)))
    ((monic_mul_leadingCoeff_inv hn).map _) P.x (by
      rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq, eval_map_algebraMap, map_mul, aeval_C,
        map_mul, show algebraMap ℚ M n.leadingCoeff⁻¹ = ((n.leadingCoeff⁻¹ : ℚ) : M) by simp,
        val_rat_cast O hQ (inv_ne_zero (leadingCoeff_ne_zero.mpr hn)), mul_one]
      exact hlt)
  have h_loc_22788 : α ∈ O := by
    have h : P.x - α ∈ O := (O.valuation_le_one_iff _).mp h_analytic_1.le
    simpa using O.sub_mem hx h
  have h_loc_22068 : ρ ∈ O :=
    mem_valuation_subring_of_generators hgm (fun k => by simpa [hg, coeff_map] using exists_mvpolynomial_of_bivariate (G.coeff k)) h_lt_505
  obtain ⟨β, hβ, h_loc_19960⟩ := weighted_support_bound O
    (G.map (aeval (R := ℚ) (⟨α, mem_algebraicClosure_iff.mpr hα⟩ : algebraicClosure ℚ M)).toRingHom)
    (hG.map _) ρ (by
      have e : (G.map (aeval (R := ℚ) (⟨α, mem_algebraicClosure_iff.mpr hα⟩ :
          algebraicClosure ℚ M)).toRingHom).map (algebraMap (algebraicClosure ℚ M) M) =
          G.map (aeval (R := ℚ) α).toRingHom := by
        rw [Polynomial.map_map]
        congr 1
        refine RingHom.ext fun c => ?_
        simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        rw [← aeval_algebraMap_apply]
        rfl
      rw [e, ← binary_eval_eq_map_eval, ← sub_zero (aevalAeval α ρ G), ← hne_106]
      exact valuation_aeval_sub_lt_one O hQ h_loc_22788 hx h_loc_22068 (by rw [← Valuation.map_neg, neg_sub]; exact h_analytic_1) G)
  obtain ⟨p', q', r', h_loc_12147⟩ := eval2_smul_of_is_homogeneous
  have hk := congrArg (aevalAeval P.x ρ) h_loc_12147
  simp only [map_add, map_mul, map_one, hne_106, mul_zero, add_zero, h_loc_19712] at hk
  have key : (derivative g).eval ρ * (aevalAeval P.x ρ q' - aevalAeval P.x ρ p' * P.D₁ ρ) = 1 := by
    linear_combination hk - aevalAeval P.x ρ p' * himp
  have e1 : P.exists_section_derivative_matrix (P.x - α) (P.y - ρ) = 1 := by
    simp [GaloisEquivariantPlaneData.exists_section_derivative_matrix, h_arg_3131, h_arg_8063, h_ne_zero_1029, h_arg_14817, derivation_eq_zero_of_vanish_on_generators P.D₁ hα, derivation_eq_zero_of_vanish_on_generators P.D₂ hα]
  have e2 : P.exists_section_derivative_matrix (ρ - β) (P.y - ρ) = P.D₁ ρ := by
    simp [GaloisEquivariantPlaneData.exists_section_derivative_matrix, h_arg_3880, h_ne_zero_1029, h_arg_14817, derivation_eq_zero_of_vanish_on_generators P.D₁ hβ, derivation_eq_zero_of_vanish_on_generators P.D₂ hβ]
  have h_ne_zero_554 : P.x - α ≠ 0 := fun h => by
    have h1 := derivation_eq_zero_of_vanish_on_generators P.D₁ (show IsAlgebraic ℚ P.x from (sub_eq_zero.mp h) ▸ hα)
    rw [h_arg_3131] at h1
    exact one_ne_zero h1
  have hsplit : a.eval ρ / (derivative g).eval ρ / (P.y - ρ) =
      a.eval ρ * aevalAeval P.x ρ q' * (P.x - α) *
          (P.exists_section_derivative_matrix (P.x - α) (P.y - ρ) / ((P.x - α) * (P.y - ρ))) +
        -(a.eval ρ * aevalAeval P.x ρ p' * (ρ - β)) *
          (P.exists_section_derivative_matrix (ρ - β) (P.y - ρ) / ((ρ - β) * (P.y - ρ))) := by
    have hinv : a.eval ρ / (derivative g).eval ρ =
        a.eval ρ * (aevalAeval P.x ρ q' - aevalAeval P.x ρ p' * P.D₁ ρ) := by
      rw [div_eq_iff hd]
      linear_combination (-(a.eval ρ)) * key
    rw [hinv, e1, e2]
    by_cases h_arg_12318 : ρ - β = 0
    · have hD : P.D₁ ρ = 0 := by rw [sub_eq_zero.mp h_arg_12318]; exact derivation_eq_zero_of_vanish_on_generators P.D₁ hβ
      rw [h_arg_12318, hD]
      field_simp
      ring
    · field_simp
      ring
  rw [hsplit]
  have h_mem_745 : a.eval ρ ∈ O := h_loc_21011 ▸ binary_eval_mem_valuation_ring O hQ hx h_loc_22068 A
  refine point_family_bound_add P O (point_family_bound_derivative_ratio P O ?_) (point_family_bound_derivative_ratio P O ?_)
  · exact valuation_mul_lt_one_of_mem_2 O (mul_mem h_mem_745 (binary_eval_mem_valuation_ring O hQ hx h_loc_22068 q')) h_analytic_1
  · rw [Valuation.map_neg]
    exact valuation_mul_lt_one_of_mem_2 O (mul_mem h_mem_745 (binary_eval_mem_valuation_ring O hQ hx h_loc_22068 p')) h_loc_19960

end has_independent_columns

theorem polynomial_direction_of_matrix_independence : has_independent_columns := has_independent_columns.presentation_relations_force_vanishing

end w_arith.Deduction_1.RationalValues_1
