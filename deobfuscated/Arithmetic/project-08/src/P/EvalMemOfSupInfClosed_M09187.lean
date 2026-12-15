module
public import P.IsAbsoluteValueBound_M99216
public import P.AevalEqMapAdjoinSimple_M44973

@[expose] public section

noncomputable section
namespace Corollaries_1.Curves_1
open NumberField Module Polynomial w_arith.V w_arith.V.EffectiveForm_1 AbcStatement_1

namespace Num_101

section Ring
variable {F : Type} [Field F] (w : AbsoluteValue F ℝ) (hw : IsNonarchimedean w)

private def finite_place_subring_1 : Subring F where
  carrier := {a | w a ≤ 1}
  mul_mem' {a b} ha hb := by
    change w (a * b) ≤ 1
    change w a ≤ 1 at ha
    change w b ≤ 1 at hb
    rw [map_mul]
    nlinarith [w.nonneg a, w.nonneg b]
  one_mem' := by simp
  add_mem' {a b} ha hb := (hw a b).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' {a} ha := by simpa [AbsoluteValue.map_neg] using ha

private def bounded_polynomial_subring : Subring F[X] := (mapRingHom (finite_place_subring_1 w hw).subtype).range

private lemma mem_bounded_polynomial_iff {p : F[X]} : p ∈ bounded_polynomial_subring w hw ↔ ∀ n, w (p.coeff n) ≤ 1 := by
  rw [bounded_polynomial_subring, mem_map_range, Subring.range_subtype]
  rfl

private lemma derivative_mem_bounded_polynomial {p : F[X]} (hp : p ∈ bounded_polynomial_subring w hw) : derivative p ∈ bounded_polynomial_subring w hw := by
  rw [mem_bounded_polynomial_iff] at *
  intro n
  rw [coeff_derivative]
  exact (finite_place_subring_1 w hw).mul_mem (hp _)
    ((finite_place_subring_1 w hw).add_mem (natCast_mem (finite_place_subring_1 w hw) n) (finite_place_subring_1 w hw).one_mem)

private lemma constant_mem_weighted_space {a : F} (ha : w a ≤ 1) : C a ∈ bounded_polynomial_subring w hw := by
  rw [mem_bounded_polynomial_iff]
  intro n
  rw [coeff_C]
  split_ifs
  · exact ha
  · simp

private lemma eval_mem_of_sup_inf_closed {p : F[X]} (hp : p ∈ bounded_polynomial_subring w hw) {c : F} (hc : w c ≤ 1) :
    w (p.eval c) ≤ 1 := by
  obtain ⟨p', rfl⟩ := hp
  have e : (mapRingHom (finite_place_subring_1 w hw).subtype p').eval c =
      (finite_place_subring_1 w hw).subtype (p'.eval ⟨c, hc⟩) := by
    rw [coe_mapRingHom, eval_map, ← eval₂_hom]
    rfl
  rw [e]
  exact (p'.eval ⟨c, hc⟩).2

private lemma det_adjugate_mem_bounded_subring {n : ℕ} (M : Matrix (Fin n) (Fin n) F[X])
    (hM : ∀ i j, M i j ∈ bounded_polynomial_subring w hw) :
    M.det ∈ bounded_polynomial_subring w hw ∧ ∀ i j, M.adjugate i j ∈ bounded_polynomial_subring w hw := by
  choose M' hM' using hM
  have e : M = (mapRingHom (finite_place_subring_1 w hw).subtype).mapMatrix (Matrix.of M') := by
    ext i j : 1
    exact (hM' i j).symm
  refine ⟨⟨(Matrix.of M').det, ?_⟩, fun i j => ⟨(Matrix.of M').adjugate i j, ?_⟩⟩
  · rw [RingHom.map_det, ← e]
  · rw [e, ← RingHom.map_adjugate]
    rfl

variable (m : ℕ) (T : Fin (m + 1) → Fin (m + 1) → Fin (m + 1) → F[X])

private lemma derivative_numerator_mem_bounded_subring (hT : ∀ l l' a, T l l' a ∈ bounded_polynomial_subring w hw)
    (hm : w ((m + 1 : F))⁻¹ ≤ 1) (l : Fin (m + 1)) (k : ℕ) (a : Fin (m + 1)) :
    iterated_derivative_numerator_1 m T l k a ∈ bounded_polynomial_subring w hw := by
  have hC := constant_mem_weighted_space w hw hm
  obtain ⟨dif_105, hadj⟩ := det_adjugate_mem_bounded_subring w hw (polynomial_matrix_left m T) fun i j => hT i j 0
  have h_loc_16134 : ∀ l a, square_polynomial_matrix m T l a ∈ bounded_polynomial_subring w hw := fun l a => by
    simp only [square_polynomial_matrix, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul]
    exact (bounded_polynomial_subring w hw).mul_mem hC (hadj _ _)
  have hderiv : ∀ l a, polynomial_matrix_right m T l a ∈ bounded_polynomial_subring w hw := fun l a => by
    simp only [polynomial_matrix_right, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.of_apply]
    refine (bounded_polynomial_subring w hw).mul_mem hC (Subring.sum_mem _ fun j _ => (bounded_polynomial_subring w hw).mul_mem
      (Subring.sum_mem _ fun b _ => Subring.sum_mem _ fun c _ =>
        (bounded_polynomial_subring w hw).mul_mem (derivative_mem_bounded_polynomial w hw (hT _ _ _)) (hT _ _ _)) (hadj _ _))
  induction k generalizing a with
  | zero => exact h_loc_16134 l a
  | succ k ih =>
    simp only [iterated_derivative_numerator_1]
    refine (bounded_polynomial_subring w hw).add_mem ((bounded_polynomial_subring w hw).sub_mem
      ((bounded_polynomial_subring w hw).mul_mem (derivative_mem_bounded_polynomial w hw (ih a)) dif_105)
      ((bounded_polynomial_subring w hw).mul_mem ((bounded_polynomial_subring w hw).mul_mem (natCast_mem (bounded_polynomial_subring w hw) _) (ih a))
        (derivative_mem_bounded_polynomial w hw dif_105)))
      (Subring.sum_mem _ fun b _ => (bounded_polynomial_subring w hw).mul_mem (ih b) (hderiv b a))

end Ring


section Values
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

private theorem value_mul_and_algebra_map (hV : ded_100) (O : poi_100 F K) :
    (∀ x ∈ O.1, ∀ y ∈ O.1, value_1 O (x + y) = value_1 O x + value_1 O y) ∧
    (∀ x ∈ O.1, ∀ y ∈ O.1, value_1 O (x * y) = value_1 O x * value_1 O y) ∧
    ∀ c : F, value_1 O (algebraMap F K c) = c := by
  obtain ⟨φ, hφ, hc, -⟩ := (hV F K).1 O
  refine ⟨fun x hx y hy => ?_, fun x hx y hy => ?_, hc⟩
  · rw [← hφ ⟨x + y, add_mem hx hy⟩, ← hφ ⟨x, hx⟩, ← hφ ⟨y, hy⟩, ← map_add]
    rfl
  · rw [← hφ ⟨x * y, mul_mem hx hy⟩, ← hφ ⟨x, hx⟩, ← hφ ⟨y, hy⟩, ← map_mul]
    rfl

variable (w : AbsoluteValue F ℝ) (𝓑 : Med_100 F K) (O : poi_100 F K)

private def is_locally_bounded (f : K) : Prop := ∀ n : ℕ, 𝓑.D^[n] f ∈ O.1 ∧ w (value_1 O (𝓑.D^[n] f)) ≤ 1

variable {w 𝓑 O}

omit [NumberField F] in
private lemma is_locally_bounded.derivation_complexity_bound {f : K} (hf : is_locally_bounded w 𝓑 O f) : is_locally_bounded w 𝓑 O (𝓑.D f) := fun n => by
  rw [← Function.iterate_succ_apply]
  exact hf (n + 1)

omit [NumberField F] in
private lemma is_locally_bounded.locally_bounded_iterate {f : K} (hf : f ∈ O.1) (wed_100 : w (value_1 O f) ≤ 1)
    (hd : is_locally_bounded w 𝓑 O (𝓑.D f)) : is_locally_bounded w 𝓑 O f
  | 0 => ⟨hf, wed_100⟩
  | n + 1 => by
    rw [Function.iterate_succ_apply]
    exact hd n

private lemma is_locally_bounded.const (hV : ded_100) {c : F} (hc : w c ≤ 1) :
    is_locally_bounded w 𝓑 O (algebraMap F K c) := by
  refine is_locally_bounded.locally_bounded_iterate (O.2.1 c) (by rwa [(value_mul_and_algebra_map hV O).2.2]) fun n => ?_
  rw [Derivation.map_algebraMap, iterate_map_zero]
  refine ⟨O.1.zero_mem, ?_⟩
  rw [← (algebraMap F K).map_zero, (value_mul_and_algebra_map hV O).2.2, map_zero]
  exact zero_le_one

private lemma is_locally_bounded.add (hV : ded_100) (hw : IsNonarchimedean w) {f g : K}
    (hf : is_locally_bounded w 𝓑 O f) (hg : is_locally_bounded w 𝓑 O g) : is_locally_bounded w 𝓑 O (f + g) := fun n => by
  rw [iterate_map_add]
  refine ⟨add_mem (hf n).1 (hg n).1, ?_⟩
  rw [(value_mul_and_algebra_map hV O).1 _ (hf n).1 _ (hg n).1]
  exact (hw _ _).trans (max_le (hf n).2 (hg n).2)

private lemma is_locally_bounded.mul (hV : ded_100) (hw : IsNonarchimedean w) {f g : K}
    (hf : is_locally_bounded w 𝓑 O f) (hg : is_locally_bounded w 𝓑 O g) : is_locally_bounded w 𝓑 O (f * g) := by
  intro n
  induction n generalizing f g with
  | zero =>
    have eq_zero_of_rat_mul_integral : f ∈ O.1 ∧ w (value_1 O f) ≤ 1 := hf 0
    have hg0 : g ∈ O.1 ∧ w (value_1 O g) ≤ 1 := hg 0
    refine ⟨mul_mem eq_zero_of_rat_mul_integral.1 hg0.1, ?_⟩
    change w (value_1 O (f * g)) ≤ 1
    rw [(value_mul_and_algebra_map hV O).2.1 _ eq_zero_of_rat_mul_integral.1 _ hg0.1, map_mul]
    nlinarith [eq_zero_of_rat_mul_integral.2, hg0.2, w.nonneg (value_1 O f), w.nonneg (value_1 O g)]
  | succ n ih =>
    rw [Function.iterate_succ_apply, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    have h1 := ih hf hg.derivation_complexity_bound
    have h2 := ih hg hf.derivation_complexity_bound
    rw [iterate_map_add]
    refine ⟨add_mem h1.1 h2.1, ?_⟩
    rw [(value_mul_and_algebra_map hV O).1 _ h1.1 _ h2.1]
    exact (hw _ _).trans (max_le h1.2 h2.2)

private lemma is_locally_bounded.pow (hV : ded_100) (hw : IsNonarchimedean w) {f : K}
    (hf : is_locally_bounded w 𝓑 O f) (k : ℕ) : is_locally_bounded w 𝓑 O (f ^ k) := by
  induction k with
  | zero =>
    rw [pow_zero, ← (algebraMap F K).map_one]
    exact is_locally_bounded.const hV (by simp)
  | succ k ih => rw [pow_succ]; exact ih.mul hV hw hf

end Values

section Dual
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

private theorem formal_series_relation_aeval_and_value (hV : ded_100) (O : poi_100 F K) {t : K} (ht : t ∈ O.1) (p : F[X]) :
    aeval t p ∈ O.1 ∧ value_1 O (aeval t p) = p.eval (value_1 O t) := by
  obtain ⟨log_height_add_le_of_finrank_le, hmul, hc⟩ := value_mul_and_algebra_map hV O
  have ten_101 : ∀ n : ℕ, t ^ n ∈ O.1 ∧ value_1 O (t ^ n) = value_1 O t ^ n := by
    intro n
    induction n with
    | zero => exact ⟨by rw [pow_zero]; exact O.1.one_mem, by simpa using hc 1⟩
    | succ n ih =>
      refine ⟨by rw [pow_succ]; exact mul_mem ih.1 ht, ?_⟩
      rw [pow_succ, hmul _ ih.1 _ ht, ih.2, pow_succ]
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    refine ⟨by rw [map_add]; exact add_mem hp.1 hq.1, ?_⟩
    rw [map_add, log_height_add_le_of_finrank_le _ hp.1 _ hq.1, hp.2, hq.2, eval_add]
  | monomial n a =>
    have ha : algebraMap F K a ∈ O.1 := O.2.1 a
    rw [aeval_monomial, eval_monomial]
    exact ⟨mul_mem ha (ten_101 n).1, by rw [hmul _ ha _ (ten_101 n).1, hc, (ten_101 n).2]⟩

private theorem function_field_specialization (hV : ded_100) (O : poi_100 F K) {ι : Type} (s : Finset ι) (f : ι → K)
    (hf : ∀ i, f i ∈ O.1) :
    (∑ i ∈ s, f i) ∈ O.1 ∧ value_1 O (∑ i ∈ s, f i) = ∑ i ∈ s, value_1 O (f i) := by
  classical
  obtain ⟨log_height_add_le_of_finrank_le, -, hc⟩ := value_mul_and_algebra_map hV O
  induction s using Finset.induction_on with
  | empty => exact ⟨by rw [Finset.sum_empty]; exact O.1.zero_mem, by simpa using hc 0⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact ⟨add_mem (hf a) ih.1, by rw [log_height_add_le_of_finrank_le _ (hf a) _ ih.1, ih.2]⟩

private theorem dual_basis_regular (hV : ded_100) (𝓑 : Med_100 F K) (O : poi_100 F K)
    (hD : ∀ f ∈ O.1, 𝓑.D f ∈ O.1) (ht : 𝓑.t ∈ O.1) (hω : ∀ a, 𝓑.ω a ∈ O.1)
    (h_loc_16134 : ∀ a, 𝓑.dual a ∈ O.1)
    (hΔ : (field_auxiliary_poly 𝓑.m 𝓑.table).eval (value_1 O 𝓑.t) ≠ 0) (l : Fin (𝓑.m + 1)) (k : ℕ) :
    value_1 O (𝓑.D^[k] (𝓑.dual l)) =
      (∑ a, (iterated_derivative_numerator_1 𝓑.m 𝓑.table l k a).eval (value_1 O 𝓑.t) * value_1 O (𝓑.ω a)) /
        (field_auxiliary_poly 𝓑.m 𝓑.table).eval (value_1 O 𝓑.t) ^ (k + 1) := by
  obtain ⟨-, hmul, -⟩ := value_mul_and_algebra_map hV O
  have h_loc_11490 : ∀ j, 𝓑.D^[j] (𝓑.dual l) ∈ O.1 := by
    intro j
    induction j with
    | zero => exact h_loc_16134 l
    | succ j ih => rw [Function.iterate_succ_apply']; exact hD _ ih
  have h_mem_1783 : ∀ n : ℕ, aeval 𝓑.t (field_auxiliary_poly 𝓑.m 𝓑.table) ^ n ∈ O.1 ∧
      value_1 O (aeval 𝓑.t (field_auxiliary_poly 𝓑.m 𝓑.table) ^ n) =
        (field_auxiliary_poly 𝓑.m 𝓑.table).eval (value_1 O 𝓑.t) ^ n := by
    intro n
    rw [← map_pow]
    obtain ⟨h1, h2⟩ := formal_series_relation_aeval_and_value hV O ht (field_auxiliary_poly 𝓑.m 𝓑.table ^ n)
    exact ⟨h1, by rw [h2, eval_pow]⟩
  have h_loc_5629 : ∀ a, aeval 𝓑.t (iterated_derivative_numerator_1 𝓑.m 𝓑.table l k a) * 𝓑.ω a ∈ O.1 := fun a =>
    mul_mem (formal_series_relation_aeval_and_value hV O ht _).1 (hω a)
  have h := congrArg (value_1 O) (iterated_derivative_basis_expansion 𝓑 l k)
  rw [hmul _ (h_mem_1783 (k + 1)).1 _ (h_loc_11490 k), (h_mem_1783 (k + 1)).2,
    (function_field_specialization hV O Finset.univ _ h_loc_5629).2] at h
  rw [eq_div_iff (pow_ne_zero _ hΔ), mul_comm, h]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hmul _ (formal_series_relation_aeval_and_value hV O ht _).1 _ (hω a), (formal_series_relation_aeval_and_value hV O ht _).2]

theorem table_derivative_absolute_value_le (hV : ded_100) (𝓑 : Med_100 F K) (y : K) (H : ℝ) (O : poi_100 F K)
    (hP : Int_103 𝓑 y H O) (w : AbsoluteValue F ℝ) (hw : IsNonarchimedean w)
    (hT : ∀ l l' a j, w ((𝓑.table l l' a).coeff j) ≤ 1) (hm : w ((𝓑.m + 1 : F))⁻¹ ≤ 1)
    (hlo_166 : w (value_1 O 𝓑.t) ≤ 1) (hle_116 : ∀ a, w (value_1 O (𝓑.ω a)) ≤ 1)
    (hlo_106 : w ((field_auxiliary_poly 𝓑.m 𝓑.table).eval (value_1 O 𝓑.t))⁻¹ ≤ 1) (b : 𝓑.sta_100) (n : ℕ) :
    𝓑.D^[n] (𝓑.s b) ∈ O.1 ∧ w (value_1 O (𝓑.D^[n] (𝓑.s b))) ≤ 1 := by
  obtain ⟨derivation_mem_2, hdisc, h_ne_126⟩ := hP
  have h_mem_1748 : 𝓑.t ∈ O.1 := (h_ne_126 𝓑.t (Or.inl rfl)).1
  have hω : ∀ a, 𝓑.ω a ∈ O.1 := fun a => (h_ne_126 (𝓑.ω a) (Or.inr (Or.inr (Or.inl ⟨a, rfl⟩)))).1
  have h_loc_16134 : ∀ a, 𝓑.dual a ∈ O.1 := fun a =>
    (h_ne_126 (𝓑.dual a) (Or.inr (Or.inr (Or.inr ⟨a, rfl⟩)))).1
  have hΔ : (field_auxiliary_poly 𝓑.m 𝓑.table).eval (value_1 O 𝓑.t) ≠ 0 := hdisc
  have exists_mvpolynomial_of_bivariate : ∀ l k a, iterated_derivative_numerator_1 𝓑.m 𝓑.table l k a ∈ bounded_polynomial_subring w hw := fun l k a =>
    derivative_numerator_mem_bounded_subring w hw 𝓑.m 𝓑.table (fun l l' a => (mem_bounded_polynomial_iff w hw).2 (hT l l' a)) hm l k a
  have h_loc_9157 : ∀ l, is_locally_bounded w 𝓑 O (𝓑.dual l) := by
    intro l k
    have hk : 𝓑.D^[k] (𝓑.dual l) ∈ O.1 := by
      induction k with
      | zero => exact h_loc_16134 l
      | succ j ih => rw [Function.iterate_succ_apply']; exact derivation_mem_2 _ ih
    refine ⟨hk, ?_⟩
    rw [dual_basis_regular hV 𝓑 O derivation_mem_2 h_mem_1748 hω h_loc_16134 hΔ l k, div_eq_mul_inv, map_mul, ← inv_pow,
      map_pow]
    have hnum : w (∑ a, (iterated_derivative_numerator_1 𝓑.m 𝓑.table l k a).eval (value_1 O 𝓑.t) *
        value_1 O (𝓑.ω a)) ≤ 1 :=
      (finite_place_subring_1 w hw).sum_mem fun a _ => (finite_place_subring_1 w hw).mul_mem (eval_mem_of_sup_inf_closed w hw (exists_mvpolynomial_of_bivariate l k a) hlo_166)
        (hle_116 a)
    have ten_101 : w ((field_auxiliary_poly 𝓑.m 𝓑.table).eval (value_1 O 𝓑.t))⁻¹ ^ (k + 1) ≤ 1 :=
      pow_le_one₀ (w.nonneg _) hlo_106
    have h0 := pow_nonneg (w.nonneg ((field_auxiliary_poly 𝓑.m 𝓑.table).eval (value_1 O 𝓑.t))⁻¹) (k + 1)
    nlinarith [w.nonneg (∑ a, (iterated_derivative_numerator_1 𝓑.m 𝓑.table l k a).eval (value_1 O 𝓑.t) *
        value_1 O (𝓑.ω a))]
  have h_loc_14341 : is_locally_bounded w 𝓑 O 𝓑.t := by
    refine is_locally_bounded.locally_bounded_iterate h_mem_1748 hlo_166 ?_
    rw [𝓑.derivation_eq, ← (algebraMap F K).map_one]
    exact is_locally_bounded.const hV (by simp)
  exact ((h_loc_14341.pow hV hw _).mul hV hw (h_loc_9157 b.1)) n

end Dual

end Num_101

end Corollaries_1.Curves_1
