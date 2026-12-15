module
public import P.HeightBoundOfDegreewiseEstimate_M56592
public import P.FiniteDerivationApply_M60907
public import P.FinitePlaceEvalBound_M55527
public import P.ResidueCongrMul_M43385

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1
namespace subextension_degree_bound_2
open NumberField Height Module MvPolynomial w_arith.V

variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : HomogeneousCoefficientSystem ρ}
  {K : Type} [Field K] [Algebra k K] {o : Fin (r + 1)} {ξ : Fin (r + 1) → K}

def arithmetic_bounds_of_common_scale (Φ : ω.GeneratingPointData o ξ) : List (Fin Φ.n) → K → List (Fin Φ.n × K)
  | [], _ => []
  | j :: w, g => (j, word_linear_map Φ w g) :: arithmetic_bounds_of_common_scale Φ w g

theorem length_scaled_list (Φ : ω.GeneratingPointData o ξ) (w : List (Fin Φ.n)) (g : K) :
    (arithmetic_bounds_of_common_scale Φ w g).length = w.length := by
  induction w with
  | nil => rfl
  | cons j w ih => simp [arithmetic_bounds_of_common_scale, ih]

theorem mem_domain_of_val_ne_zero {F : Type} [Field F] (z : FieldValuedPoint K F) {y : K} (h : z.val y ≠ 0) : y ∈ z.A := by
  by_contra hy
  exact h (by simp [FieldValuedPoint.val, hy])

theorem telescope (Φ : ω.GeneratingPointData o ξ) {F : Type} [Field F] (z : FieldValuedPoint K F) (v : AbsoluteValue F ℝ)
    (w : List (Fin Φ.n)) (g : K)
    (hA : ∀ p ∈ arithmetic_bounds_of_common_scale Φ w g, p.2 ∈ z.A ∧ Φ.D p.1 p.2 / p.2 ∈ z.A ∧ Φ.D p.1 p.2 ∈ z.A)
    (h0 : z.val (word_linear_map Φ w g) ≠ 0) :
    (∀ p ∈ arithmetic_bounds_of_common_scale Φ w g, Φ.D p.1 p.2 ≠ 0) ∧ z.val g ≠ 0 ∧
      -Real.log (v (z.val g)) = ((arithmetic_bounds_of_common_scale Φ w g).map fun p => Real.log (v (z.val (Φ.D p.1 p.2 / p.2)))).sum -
        Real.log (v (z.val (word_linear_map Φ w g))) := by
  induction w with
  | nil => exact ⟨by simp [arithmetic_bounds_of_common_scale], h0, by simp [arithmetic_bounds_of_common_scale]⟩
  | cons j w ih =>
    have hu := hA (j, word_linear_map Φ w g) List.mem_cons_self
    have h_loc_14607 : z.val (Φ.D j (word_linear_map Φ w g)) ≠ 0 := h0
    have h_ne_zero_393 : Φ.D j (word_linear_map Φ w g) ≠ 0 := fun h => h_loc_14607 (by rw [h, z.place_val_zero])
    have hu0 : word_linear_map Φ w g ≠ 0 := fun h => h_ne_zero_393 (by rw [h, map_zero])
    have hmul : z.val (Φ.D j (word_linear_map Φ w g) / word_linear_map Φ w g) * z.val (word_linear_map Φ w g) =
        z.val (Φ.D j (word_linear_map Φ w g)) := by
      rw [← z.residue_congr_mul hu.2.1 hu.1, div_mul_cancel₀ _ hu0]
    have hzu : z.val (word_linear_map Φ w g) ≠ 0 := fun h => h_loc_14607 (by rw [← hmul, h, mul_zero])
    have hq : z.val (Φ.D j (word_linear_map Φ w g) / word_linear_map Φ w g) ≠ 0 := fun h => h_loc_14607 (by rw [← hmul, h, zero_mul])
    obtain ⟨ih1, ih2, ih3⟩ := ih (fun p hp => hA p (List.mem_cons_of_mem _ hp)) hzu
    refine ⟨fun p hp => ?_, ih2, ?_⟩
    · rcases List.mem_cons.1 hp with rfl | hp
      · exact h_ne_zero_393
      · exact ih1 p hp
    · rw [show arithmetic_bounds_of_common_scale Φ (j :: w) g = (j, word_linear_map Φ w g) :: arithmetic_bounds_of_common_scale Φ w g from rfl, List.map_cons, List.sum_cons, ih3,
        word_linear_map_cons, ← hmul, map_mul, Real.log_mul (v.pos hq).ne' (v.pos hzu).ne']
      ring

theorem exists_subtype_list {α : Type} {p : α → Prop} (l : List α) (h : ∀ a ∈ l, p a) :
    ∃ L : List {a // p a}, L.map Subtype.val = l := by
  induction l with
  | nil => exact ⟨[], rfl⟩
  | cons a l ih =>
    obtain ⟨L, hL⟩ := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    exact ⟨⟨a, h a List.mem_cons_self⟩ :: L, by simp [hL]⟩

theorem sum_get_eq_list_sum {α : Type} (L : List α) (f : α → ℝ) {N : ℕ} (hN : L.length ≤ N) :
    ∑ s ∈ Finset.range N, ((L[s]?).map f).getD 0 = (L.map f).sum := by
  induction L generalizing N with
  | nil => simp
  | cons a L ih =>
    obtain ⟨N, rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by simp at hN; omega⟩
    rw [Finset.sum_range_succ']
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some, Option.getD_some,
      List.map_cons, List.sum_cons]
    rw [ih (by simpa using hN)]
    ring

theorem aeval_scaled_algebra_map_of_homogeneous {p : MvPolynomial (Fin (r + 1)) k} {e : ℕ} (hp : p.IsHomogeneous e) (c : K)
    (x : Fin (r + 1) → K) : aeval (fun l => c * x l) p = c ^ e * aeval x p := by
  conv_lhs => rw [p.as_sum]
  conv_rhs => rw [p.as_sum]
  rw [map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα => ?_
  have exists_weighted_homogeneous_monic_relation := hp (mem_support_iff.mp hα)
  simp only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one, Finsupp.sum] at exists_weighted_homogeneous_monic_relation
  rw [aeval_monomial, aeval_monomial, Finsupp.prod, Finsupp.prod]
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, exists_weighted_homogeneous_monic_relation]
  ring

theorem aeval_eq_coordinate_mul_pow {ι' : Type} (σ : ι' → MvPolynomial (Fin (r + 1)) k) {e : ℕ} {i : ι'}
    (hσ : (σ i).IsHomogeneous e) {b : Fin (r + 1)} (hb : ξ b ≠ 0) :
    aeval ξ (σ i) = polynomial_coordinate_value ξ σ b i * ξ b ^ e := by
  have h : ξ = fun l => ξ b * (ξ l / ξ b) := funext fun l => by field_simp
  rw [polynomial_coordinate_value, mul_comm]
  conv_lhs => rw [h]
  exact aeval_scaled_algebra_map_of_homogeneous hσ _ _

theorem dominant_coordinate_bound (Φ : ω.GeneratingPointData o ξ) {ι' : Type} [Finite ι'] (σ : ι' → MvPolynomial (Fin (r + 1)) k)
    {e : ℕ} (hσ : ∀ i, (σ i).IsHomogeneous e) {F : Type} [Field F] (z : FieldValuedPoint K F) (v : AbsoluteValue F ℝ)
    (b : Fin (r + 1)) (hb : ∀ l, v (z.val (ξ l)) ≤ v (z.val (ξ b))) (analytic_polynomial_condition_of_special_linear : z.val (ξ b) ≠ 0)
    (y : ι' × List (Fin Φ.n)) (hcf : polynomial_coordinate_value ξ σ b y.1 ∈ z.A)
    (hA : ∀ p ∈ arithmetic_bounds_of_common_scale Φ y.2 (polynomial_coordinate_value ξ σ b y.1), p.2 ∈ z.A ∧ Φ.D p.1 p.2 / p.2 ∈ z.A ∧ Φ.D p.1 p.2 ∈ z.A)
    {κ : ℝ} (hy : 1 ≤ κ * v (z.val (word_linear_map Φ y.2 (polynomial_coordinate_value ξ σ b y.1)))) :
    Real.log ((⨆ l, v (z.val (ξ l))) ^ e / ⨆ i, v (z.val (aeval ξ (σ i)))) ≤
      ((arithmetic_bounds_of_common_scale Φ y.2 (polynomial_coordinate_value ξ σ b y.1)).map fun p => Real.log (v (z.val (Φ.D p.1 p.2 / p.2)))).sum +
        Real.log κ := by
  have h_loc_5200 : ξ b ∈ z.A := mem_domain_of_val_ne_zero z analytic_polynomial_condition_of_special_linear
  have h_mem_1352 : ξ b ≠ 0 := fun h => analytic_polynomial_condition_of_special_linear (by rw [h, z.place_val_zero])
  have hw0 : z.val (word_linear_map Φ y.2 (polynomial_coordinate_value ξ σ b y.1)) ≠ 0 := by
    intro h
    rw [h, map_zero, mul_zero] at hy
    linarith
  obtain ⟨-, hg0, h_mem_1115⟩ := telescope Φ z v y.2 _ hA hw0
  have h_loc_10126 := v.pos hw0
  have hκ : 0 < κ := by
    by_contra h
    push_neg at h
    nlinarith
  have h_le_5323 : -Real.log (v (z.val (word_linear_map Φ y.2 (polynomial_coordinate_value ξ σ b y.1)))) ≤ Real.log κ := by
    have := Real.log_le_log (by norm_num) hy
    rw [Real.log_one, Real.log_mul hκ.ne' h_loc_10126.ne'] at this
    linarith
  have h_lt_565 : 0 < v (z.val (ξ b)) := v.pos analytic_polynomial_condition_of_special_linear
  have hsup : (⨆ l, v (z.val (ξ l))) = v (z.val (ξ b)) :=
    le_antisymm (ciSup_le hb) (le_ciSup (f := fun l => v (z.val (ξ l))) (Set.finite_range _).bddAbove b)
  have hlo_102 : z.val (aeval ξ (σ y.1)) = z.val (polynomial_coordinate_value ξ σ b y.1) * z.val (ξ b) ^ e := by
    rw [aeval_eq_coordinate_mul_pow σ (hσ y.1) h_mem_1352, z.residue_congr_mul hcf (pow_mem h_loc_5200 e), z.valuation_bound_of_curve_expansion h_loc_5200]
  have h_lt_596 : 0 < v (z.val (polynomial_coordinate_value ξ σ b y.1)) := v.pos hg0
  have h_lt_64 : 0 < v (z.val (polynomial_coordinate_value ξ σ b y.1)) * v (z.val (ξ b)) ^ e := mul_pos h_lt_596 (pow_pos h_lt_565 e)
  have hle : v (z.val (polynomial_coordinate_value ξ σ b y.1)) * v (z.val (ξ b)) ^ e ≤ ⨆ i, v (z.val (aeval ξ (σ i))) := by
    rw [← map_pow, ← map_mul, ← hlo_102]
    exact le_ciSup (f := fun i => v (z.val (aeval ξ (σ i)))) (Set.finite_range _).bddAbove y.1
  have hc0 := h_lt_596.ne'
  have h_loc_24386 := (pow_pos h_lt_565 e).ne'
  rw [hsup]
  calc Real.log (v (z.val (ξ b)) ^ e / ⨆ i, v (z.val (aeval ξ (σ i))))
      ≤ Real.log (v (z.val (ξ b)) ^ e / (v (z.val (polynomial_coordinate_value ξ σ b y.1)) * v (z.val (ξ b)) ^ e)) :=
        Real.log_le_log (div_pos (pow_pos h_lt_565 e) (lt_of_lt_of_le h_lt_64 hle))
          (div_le_div_of_nonneg_left (pow_pos h_lt_565 e).le h_lt_64 hle)
    _ = -Real.log (v (z.val (polynomial_coordinate_value ξ σ b y.1))) := by
        rw [show v (z.val (ξ b)) ^ e / (v (z.val (polynomial_coordinate_value ξ σ b y.1)) * v (z.val (ξ b)) ^ e) =
          (v (z.val (polynomial_coordinate_value ξ σ b y.1)))⁻¹ by field_simp, Real.log_inv]
    _ ≤ _ := by rw [h_mem_1115]; linarith

end subextension_degree_bound_2

open NumberField Module MvPolynomial w_arith.V

theorem subextension_degree_bound_1 : subextension_degree_bound_2 := by
  intro h_le_986 k _ _ r ι ρ hρ ω K _ _ o ξ Φ ι' _ σ e hσ hNO
  classical
  haveI : Fintype ι' := Fintype.ofFinite ι'
  have hrel := fun b (hb : ξ b ≠ 0) => subextension_degree_bound_2.exists_integral_polynomial_relation Φ σ hNO b hb
  choose Y 𝒢 cs M hY using hrel
  let rank_bound : Fin (r + 1) → Finset (ι' × List (Fin Φ.n)) := fun b => if hb : ξ b ≠ 0 then Y b hb else ∅
  let h_loc_8437 : Fin (r + 1) → Finset K := fun b => if hb : ξ b ≠ 0 then 𝒢 b hb else ∅
  let h_loc_15237 : Fin (r + 1) → Finset k := fun b => if hb : ξ b ≠ 0 then cs b hb else ∅
  let analytic_polynomial_bound_3 : Fin (r + 1) → ℕ := fun b => if hb : ξ b ≠ 0 then M b hb else 0
  let h_loc_4537 : Finset (Fin (r + 1) × (ι' × List (Fin Φ.n))) :=
    Finset.univ.biUnion fun b => (rank_bound b).image fun y => (b, y)
  let N : ℕ := ∑ p ∈ h_loc_4537, p.2.2.length
  let h_loc_16827 : Finset (Fin Φ.n × K) :=
    h_loc_4537.biUnion fun p => (subextension_degree_bound_2.arithmetic_bounds_of_common_scale Φ p.2.2 (subextension_degree_bound_2.polynomial_coordinate_value ξ σ p.1 p.2.1)).toFinset
  let S' : Finset (Fin Φ.n × K) := h_loc_16827.filter fun p => Φ.D p.1 p.2 ≠ 0
  let h_loc_22726 : Finset k := insert 1 (Finset.univ.biUnion h_loc_15237)
  obtain ⟨R, h_arg_9769, hR, h_arg_10733, hcons⟩ := subextension_degree_bound_2.exists_embedding_with_place_bounds h_loc_22726
  let h_loc_24963 : ℕ := 1 + ∑ b, analytic_polynomial_bound_3 b
  let h_loc_21800 : Finset K := Finset.univ.biUnion h_loc_8437 ∪ Finset.univ.image ξ ∪
    Finset.univ.biUnion (fun b => Finset.univ.image fun l => ξ l / ξ b) ∪
    Finset.univ.biUnion (fun b => Finset.univ.image fun i => subextension_degree_bound_2.polynomial_coordinate_value ξ σ b i) ∪
    h_loc_16827.biUnion fun p => {p.2, Φ.D p.1 p.2 / p.2, Φ.D p.1 p.2}
  have h_loc_18716 := h_le_986 k r ι ρ hρ ω K o ξ Φ {p // p ∈ S'} (fun β => β.1.2) (fun β => β.1.1)
    fun β => (Finset.mem_filter.1 β.2).2
  have hsum := HomogeneousCoefficientSystem.projective_point_field_condition.pol_100 (P := fun _ => _) (Finset.range N) fun _ _ => h_loc_18716
  refine ⟨N, hsum.mono h_loc_21800 0 fun d => ⟨d * (Real.log (h_loc_24963 * h_arg_9769) + Real.log R), ?_⟩⟩
  intro F _ _ hd z hz hk t ⟨T, ht⟩
  have h_loc_22566 : ∀ b (hb : ξ b ≠ 0), ∀ g ∈ 𝒢 b hb, g ∈ z.A := fun b hb g hg =>
    hz g (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_biUnion.2 ⟨b, Finset.mem_univ _, by rw [show h_loc_8437 b = 𝒢 b hb from dif_pos hb]; exact hg⟩)))))
  have h_mem_1171 : ∀ b l, ξ l / ξ b ∈ z.A := fun b l =>
    hz _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_biUnion.2 ⟨b, Finset.mem_univ _, Finset.mem_image_of_mem (fun l => ξ l / ξ b) (Finset.mem_univ l)⟩))))
  have h_mem_422 : ∀ b i, subextension_degree_bound_2.polynomial_coordinate_value ξ σ b i ∈ z.A := fun b i =>
    hz _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨b, Finset.mem_univ _,
      Finset.mem_image_of_mem (fun i => subextension_degree_bound_2.polynomial_coordinate_value ξ σ b i) (Finset.mem_univ i)⟩)))
  have h_mem_2395 : ∀ p ∈ h_loc_16827, p.2 ∈ z.A ∧ Φ.D p.1 p.2 / p.2 ∈ z.A ∧ Φ.D p.1 p.2 ∈ z.A := fun p hp =>
    ⟨hz _ (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨p, hp, by simp⟩)),
      hz _ (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨p, hp, by simp⟩)),
      hz _ (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨p, hp, by simp⟩))⟩
  have h_loc_3221 : ∀ b (hb : ξ b ≠ 0), ∀ y ∈ Y b hb, (b, y) ∈ h_loc_4537 := fun b hb y hy =>
    Finset.mem_biUnion.2 ⟨b, Finset.mem_univ _, by
      rw [show rank_bound b = Y b hb from dif_pos hb]; exact Finset.mem_image_of_mem _ hy⟩
  have h_mem_593 : ∀ q ∈ h_loc_4537, ∀ p ∈ subextension_degree_bound_2.arithmetic_bounds_of_common_scale Φ q.2.2 (subextension_degree_bound_2.polynomial_coordinate_value ξ σ q.1 q.2.1),
      p ∈ h_loc_16827 := fun q hq p hp => Finset.mem_biUnion.2 ⟨q, hq, List.mem_toFinset.2 hp⟩
  let φ : k →+* F :=
    { toFun := fun c => z.val (algebraMap k K c)
      map_one' := by rw [map_one, z.val_100]
      map_mul' := fun a b => by rw [map_mul, z.residue_congr_mul (hk a) (hk b)]
      map_zero' := by rw [map_zero, z.place_val_zero]
      map_add' := fun a b => by rw [map_add, z.has_value_at_add (hk a) (hk b)] }
  have key : ∀ (f : F → ℝ) (v : AbsoluteValue F ℝ), (∀ x, f x = v x) → ∀ μ : ℝ, 1 ≤ μ →
      (∀ c ∈ h_loc_22726, f (z.val (algebraMap k K c)) ≤ μ) →
      ∃ L : List {p // p ∈ S'}, L.length ≤ N ∧
        Real.log ((⨆ l, f (z.val (ξ l))) ^ e / ⨆ i, f (z.val (aeval ξ (σ i)))) ≤
          (L.map fun β => Real.log (f (z.val (Φ.D β.1.1 β.1.2 / β.1.2)))).sum + Real.log (h_loc_24963 * μ) ∧
        (IsNonarchimedean v → Real.log ((⨆ l, f (z.val (ξ l))) ^ e / ⨆ i, f (z.val (aeval ξ (σ i)))) ≤
          (L.map fun β => Real.log (f (z.val (Φ.D β.1.1 β.1.2 / β.1.2)))).sum + Real.log μ) := by
    intro f v hf μ hμ hc
    obtain rfl : f = ⇑v := funext hf
    obtain ⟨b, -, hbmax⟩ := Finset.exists_max_image Finset.univ (fun l => v (z.val (ξ l))) Finset.univ_nonempty
    have bounded_field_representation_one : v (z.val (ξ o)) = 1 := by rw [Φ.reindex_auxiliary_polynomial.2.1, z.val_100, map_one]
    have analytic_polynomial_condition_of_special_linear : z.val (ξ b) ≠ 0 := fun h => by
      have := hbmax o (Finset.mem_univ _)
      rw [bounded_field_representation_one, h, map_zero] at this
      linarith
    have h_loc_5200 := subextension_degree_bound_2.mem_domain_of_val_ne_zero z analytic_polynomial_condition_of_special_linear
    have h_mem_1352 : ξ b ≠ 0 := fun h => analytic_polynomial_condition_of_special_linear (by rw [h, z.place_val_zero])
    have hX := v.pos analytic_polynomial_condition_of_special_linear
    have h_loc_12721 : ∀ l, v (z.val (ξ l / ξ b)) ≤ 1 := fun l => by
      have h := z.residue_congr_mul (h_mem_1171 b l) h_loc_5200
      rw [div_mul_cancel₀ _ h_mem_1352] at h
      have := hbmax l (Finset.mem_univ _)
      rw [h, map_mul] at this
      nlinarith
    have hcs : ∀ c ∈ cs b h_mem_1352, v (z.val (algebraMap k K c)) ≤ μ := fun c hc' =>
      hc c (Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨b, Finset.mem_univ _, by
        rw [show h_loc_15237 b = cs b h_mem_1352 from dif_pos h_mem_1352]; exact hc'⟩))
    obtain ⟨y, h_loc_7960, hy1, hy2⟩ := hY b h_mem_1352 F z (h_loc_22566 b h_mem_1352) hk v μ hμ hcs h_loc_12721
    have hq := h_loc_3221 b h_mem_1352 y h_loc_7960
    have h_loc_19519 := fun p hp => h_mem_2395 p (h_mem_593 (b, y) hq p hp)
    have h_ne_zero_29 : z.val (subextension_degree_bound_2.word_linear_map Φ y.2 (subextension_degree_bound_2.polynomial_coordinate_value ξ σ b y.1)) ≠ 0 := fun h => by
      rw [h, map_zero, mul_zero] at hy1
      linarith
    obtain ⟨hD, -, -⟩ := subextension_degree_bound_2.telescope Φ z v y.2 _ h_loc_19519 h_ne_zero_29
    have h_mem_2308 : ∀ p ∈ subextension_degree_bound_2.arithmetic_bounds_of_common_scale Φ y.2 (subextension_degree_bound_2.polynomial_coordinate_value ξ σ b y.1), p ∈ S' := fun p hp =>
      Finset.mem_filter.2 ⟨h_mem_593 (b, y) hq p hp, hD p hp⟩
    obtain ⟨L, hL⟩ := subextension_degree_bound_2.exists_subtype_list _ h_mem_2308
    have h_loc_4255 : (L.map fun β => Real.log (v (z.val (Φ.D β.1.1 β.1.2 / β.1.2)))).sum =
        ((subextension_degree_bound_2.arithmetic_bounds_of_common_scale Φ y.2 (subextension_degree_bound_2.polynomial_coordinate_value ξ σ b y.1)).map
          fun p => Real.log (v (z.val (Φ.D p.1 p.2 / p.2)))).sum := by
      rw [← hL, List.map_map]
      rfl
    refine ⟨L, ?_, ?_, ?_⟩
    · rw [← List.length_map (f := Subtype.val), hL, subextension_degree_bound_2.length_scaled_list]
      exact Finset.single_le_sum (f := fun p : Fin (r + 1) × (ι' × List (Fin Φ.n)) => p.2.2.length)
        (fun _ _ => Nat.zero_le _) hq
    · rw [h_loc_4255]
      have h_le_5587 : (M b h_mem_1352 : ℝ) ≤ h_loc_24963 := by
        have h1 := Finset.single_le_sum (f := analytic_polynomial_bound_3) (fun _ _ => Nat.zero_le _) (Finset.mem_univ b)
        rw [show analytic_polynomial_bound_3 b = M b h_mem_1352 from dif_pos h_mem_1352] at h1
        have : M b h_mem_1352 ≤ h_loc_24963 := by show M b h_mem_1352 ≤ 1 + ∑ b, analytic_polynomial_bound_3 b; omega
        exact_mod_cast this
      have hpos : 0 < (M b h_mem_1352 : ℝ) * μ := by
        by_contra h
        push_neg at h
        nlinarith [v.pos h_ne_zero_29]
      have := subextension_degree_bound_2.dominant_coordinate_bound Φ σ hσ z v b (fun l => hbmax l (Finset.mem_univ l)) analytic_polynomial_condition_of_special_linear y (h_mem_422 b y.1)
        h_loc_19519 hy1
      have exh_100 : Real.log ((M b h_mem_1352 : ℝ) * μ) ≤ Real.log ((h_loc_24963 : ℝ) * μ) :=
        Real.log_le_log hpos (mul_le_mul_of_nonneg_right h_le_5587 (by linarith))
      linarith
    · intro hnon
      rw [h_loc_4255]
      exact subextension_degree_bound_2.dominant_coordinate_bound Φ σ hσ z v b (fun l => hbmax l (Finset.mem_univ l)) analytic_polynomial_condition_of_special_linear y (h_mem_422 b y.1)
        h_loc_19519 (hy2 hnon)
  have hinf : ∀ v : InfinitePlace F, ∃ L : List {p // p ∈ S'}, L.length ≤ N ∧
      Real.log ((⨆ l, v (z.val (ξ l))) ^ e / ⨆ i, v (z.val (aeval ξ (σ i)))) ≤
        (L.map fun β => Real.log (v (z.val (Φ.D β.1.1 β.1.2 / β.1.2)))).sum + Real.log (h_loc_24963 * h_arg_9769) := fun v =>
    let ⟨L, hL, h1, _⟩ := key v v.1 (fun _ => rfl) h_arg_9769 h_arg_10733 fun c hc => (hcons F φ).2 v c hc
    ⟨L, hL, h1⟩
  have hfin : ∀ w : FinitePlace F, ∃ L : List {p // p ∈ S'}, L.length ≤ N ∧
      Real.log ((⨆ l, w (z.val (ξ l))) ^ e / ⨆ i, w (z.val (aeval ξ (σ i)))) ≤
        (L.map fun β => Real.log (w (z.val (Φ.D β.1.1 β.1.2 / β.1.2)))).sum - Real.log (w (R : F)) := by
    intro w
    have h_lt_205 : 0 < w (R : F) := FinitePlace.pos_iff.2 (Nat.cast_ne_zero.2 hR.ne')
    have hR1 : w (R : F) ≤ 1 := by
      have := (hcons F φ).1 w 1 (Finset.mem_insert_self _ _)
      rwa [map_one, map_one, one_mul] at this
    obtain ⟨L, hL, -, h2⟩ := key w w.1 (fun _ => rfl) (1 / w (R : F)) (by rw [le_div_iff₀ h_lt_205]; linarith)
      (fun c hc => by rw [le_div_iff₀ h_lt_205]; exact (hcons F φ).1 w c hc)
    refine ⟨L, hL, ?_⟩
    have := h2 fun x y => w.add_le x y
    rwa [one_div, Real.log_inv, ← sub_eq_add_neg] at this
  choose NondegenerateAdjointRepresentation h_le_3234 using hinf
  choose ArithmeticCompatibility h_ne_zero_1086 using hfin
  let sec_103 : Option {p // p ∈ S'} → F := fun β => β.elim 1 fun β => z.val (Φ.D β.1.1 β.1.2 / β.1.2)
  let eva_110 : Option {p // p ∈ S'} → Unit → F := fun β _ => β.elim 1 fun β => z.val β.1.2
  let a : ℕ → InfinitePlace F → Option {p // p ∈ S'} := fun s v => (NondegenerateAdjointRepresentation v)[s]?
  let map_polynomial_family_comp : ℕ → FinitePlace F → Option {p // p ∈ S'} := fun s w => if w ∈ T then (ArithmeticCompatibility w)[s]? else none
  let fs : ℕ → ℝ := fun s => w_arith.V.adelic_height sec_103 eva_110 (a s) (map_polynomial_family_comp s)
  refine ⟨∑ s ∈ Finset.range N, fs s, ⟨fs, fun s _ => ⟨a s, map_polynomial_family_comp s, rfl⟩, le_rfl⟩, ?_⟩
  have hs : ∀ s, ∑ v : InfinitePlace F, (v.mult : ℝ) *
        (((NondegenerateAdjointRepresentation v)[s]?).map fun β => Real.log (v (z.val (Φ.D β.1.1 β.1.2 / β.1.2)))).getD 0 +
      ∑ w ∈ T, ((((ArithmeticCompatibility w)[s]?).map fun β => Real.log (w (z.val (Φ.D β.1.1 β.1.2 / β.1.2)))).getD 0 -
        (((ArithmeticCompatibility w)[s]?).map fun _ => Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)).getD 0) ≤ fs s := by
    intro s
    simp only [fs, w_arith.V.adelic_height]
    refine add_le_add (le_of_eq (Finset.sum_congr rfl fun v _ => ?_)) ?_
    · congr 1
      cases h : (NondegenerateAdjointRepresentation v)[s]? <;> simp [a, sec_103, h]
    · rw [finsum_eq_sum_of_support_subset _ (s := T) ?_]
      · refine Finset.sum_le_sum fun w hw => ?_
        have hex_100 := Real.log_natCast_nonneg (Ideal.absNorm w.maximalIdeal.asIdeal)
        cases h : (ArithmeticCompatibility w)[s]? with
        | none => simp [map_polynomial_family_comp, hw, h, sec_103, eva_110]
        | some β =>
          simp only [map_polynomial_family_comp, if_pos hw, h, sec_103, eva_110, Option.map_some, Option.getD_some, Option.elim_some]
          split_ifs <;> linarith
      · refine Function.support_subset_iff'.2 fun w hT => ?_
        simp only [map_polynomial_family_comp, if_neg (show w ∉ T from hT)]
        simp only [sec_103, eva_110, Option.elim_none, map_one, Real.log_one, ne_eq, not_true_eq_false, exists_const,
          if_false, sub_zero]
  have e1 : ∑ s ∈ Finset.range N, ∑ v : InfinitePlace F, (v.mult : ℝ) *
        (((NondegenerateAdjointRepresentation v)[s]?).map fun β => Real.log (v (z.val (Φ.D β.1.1 β.1.2 / β.1.2)))).getD 0 =
      ∑ v : InfinitePlace F, (v.mult : ℝ) *
        ((NondegenerateAdjointRepresentation v).map fun β => Real.log (v (z.val (Φ.D β.1.1 β.1.2 / β.1.2)))).sum := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun v _ => by rw [← Finset.mul_sum, subextension_degree_bound_2.sum_get_eq_list_sum _ _ (h_le_3234 v).1]
  have e2 : ∑ s ∈ Finset.range N, ∑ w ∈ T,
        ((((ArithmeticCompatibility w)[s]?).map fun β => Real.log (w (z.val (Φ.D β.1.1 β.1.2 / β.1.2)))).getD 0 -
          (((ArithmeticCompatibility w)[s]?).map fun _ => Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)).getD 0) =
      ∑ w ∈ T, (((ArithmeticCompatibility w).map fun β => Real.log (w (z.val (Φ.D β.1.1 β.1.2 / β.1.2)))).sum -
        (ArithmeticCompatibility w).length * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Finset.sum_sub_distrib, subextension_degree_bound_2.sum_get_eq_list_sum _ _ (h_ne_zero_1086 w).1,
      subextension_degree_bound_2.sum_get_eq_list_sum _ _ (h_ne_zero_1086 w).1]
    simp
  have h_loc_16056 : ∑ v : InfinitePlace F, (v.mult : ℝ) *
        ((NondegenerateAdjointRepresentation v).map fun β => Real.log (v (z.val (Φ.D β.1.1 β.1.2 / β.1.2)))).sum +
      ∑ w ∈ T, (((ArithmeticCompatibility w).map fun β => Real.log (w (z.val (Φ.D β.1.1 β.1.2 / β.1.2)))).sum -
        (ArithmeticCompatibility w).length * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) ≤ ∑ s ∈ Finset.range N, fs s := by
    rw [← e1, ← e2, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun s _ => hs s
  have h_loc_2456 : ∑ v : InfinitePlace F, (v.mult : ℝ) = d := by
    rw [← hd]
    exact_mod_cast InfinitePlace.sum_mult_eq
  have hI : ∑ v : InfinitePlace F, (v.mult : ℝ) *
        Real.log ((⨆ l, v (z.val (ξ l))) ^ e / ⨆ i, v (z.val (aeval ξ (σ i)))) ≤
      ∑ v : InfinitePlace F, (v.mult : ℝ) *
        ((NondegenerateAdjointRepresentation v).map fun β => Real.log (v (z.val (Φ.D β.1.1 β.1.2 / β.1.2)))).sum + d * Real.log (h_loc_24963 * h_arg_9769) := by
    rw [← h_loc_2456, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun v _ => by
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (h_le_3234 v).2 (Nat.cast_nonneg _)
  have hF : ∑ w ∈ T, (Real.log ((⨆ l, w (z.val (ξ l))) ^ e / ⨆ i, w (z.val (aeval ξ (σ i)))) -
        N * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) ≤
      ∑ w ∈ T, (((ArithmeticCompatibility w).map fun β => Real.log (w (z.val (Φ.D β.1.1 β.1.2 / β.1.2)))).sum -
        (ArithmeticCompatibility w).length * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) +
      ∑ w ∈ T, -Real.log (w (R : F)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun w _ => ?_
    have h1 := (h_ne_zero_1086 w).2
    have h2 : ((ArithmeticCompatibility w).length : ℝ) * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤
        N * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (h_ne_zero_1086 w).1) (Real.log_natCast_nonneg _)
    linarith
  have h_mem_1901 := subextension_degree_bound_2.sum_neg_log_places_le hR T
  rw [hd] at h_mem_1901
  have hc0 : 0 ≤ Real.log (h_loc_24963 * h_arg_9769) + Real.log R := by
    have h1 : (1 : ℝ) ≤ h_loc_24963 := by exact_mod_cast (show 1 ≤ h_loc_24963 by omega)
    have := Real.log_nonneg (one_le_mul_of_one_le_of_one_le h1 h_arg_10733)
    linarith [Real.log_natCast_nonneg R]
  have coefficient_norm_4 := HomogeneousCoefficientSystem.one_le_one_add_log_discr F
  have hlast : (d : ℝ) * (Real.log (h_loc_24963 * h_arg_9769) + Real.log R) ≤
      d * (Real.log (h_loc_24963 * h_arg_9769) + Real.log R) * (1 + Real.log |(discr F : ℝ)|) :=
    le_mul_of_one_le_right (mul_nonneg (Nat.cast_nonneg d) hc0) coefficient_norm_4
  rw [ht]
  nlinarith [hI, hF, h_loc_16056, h_mem_1901, hlast]

end Corollaries_1.LogCotangent_1
