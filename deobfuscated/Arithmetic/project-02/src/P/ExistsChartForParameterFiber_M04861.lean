module
public import P.Value_M53349

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1
open Module MvPolynomial
variable {k : Type} [Field k] {r : ℕ} {ι ι' : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : HomogeneousCoefficientSystem ρ}
  {E K L L' L'' : Type} [Field E] [Field K] [Field L] [Field L'] [Field L''] [Algebra k E] [Algebra k K]
  [Algebra k L] [Algebra k L'] [Algebra k L'']

private theorem aeval_smul_of_is_homogeneous {R S σ : Type} [CommSemiring R] [CommSemiring S] [Algebra R S]
    [Fintype σ] {p : MvPolynomial σ R} {e : ℕ} (hp : p.IsHomogeneous e) (u : S) (x : σ → S) :
    aeval (u • x) p = u ^ e * aeval x p := by
  classical
  simp only [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have exists_weighted_homogeneous_monic_relation : ∑ i, d i = e := by
    have := hp (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, exists_weighted_homogeneous_monic_relation]
  ring

private theorem aeval_alg_hom_apply {σ R A B : Type} [CommSemiring R] [CommSemiring A] [CommSemiring B]
    [Algebra R A] [Algebra R B] (f : A →ₐ[R] B) (x : σ → A) (p : MvPolynomial σ R) :
    aeval (fun l => f (x l)) p = f (aeval x p) := by
  rw [← AlgHom.comp_apply, comp_aeval]

private theorem aeval_sum_elim_map {A B : Type} [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
    (f : A →ₐ[k] B) (x y : Fin (r + 1) → A) (p : MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k) :
    aeval (Sum.elim (fun l => f (x l)) fun l => f (y l)) p = f (aeval (Sum.elim x y) p) := by
  have : (Sum.elim (fun l => f (x l)) fun l => f (y l)) = fun s => f (Sum.elim x y s) := by
    funext s; cases s <;> rfl
  rw [this, aeval_alg_hom_apply]

private theorem derivation_mv_polynomial_aeval (D : Derivation k L L) (x : Fin (r + 1) → L) (p : MvPolynomial (Fin (r + 1)) k) :
    D (aeval x p) = ∑ l, D (x l) * aeval x (pderiv l p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq, mul_add, Finset.sum_add_distrib]
  | mul_X p i hp =>
    simp only [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, hp, Finset.mul_sum, pderiv_X,
      Pi.single_apply, map_add, mul_add, Finset.sum_add_distrib]
    simp [apply_ite, mul_comm, mul_left_comm]

private theorem derivation_tangent {x : Fin (r + 1) → L} (hx : x ≠ 0) (h : ∀ i, aeval x (ρ i) = 0)
    (D : Derivation k L L) : w_arith.AmpleCotangent_1.Tangent_1 ρ x (fun l => D (x l)) :=
  ⟨hx, fun i => ⟨h i, by rw [← derivation_mv_polynomial_aeval, h i, map_zero]⟩⟩

theorem exists_homogenization_of_total_degree_le {E : Type} [CommRing E] (q : MvPolynomial (Fin (r + 1)) E) (b : Fin (r + 1)) (N : ℕ)
    (hN : q.totalDegree ≤ N) : ∃ p : MvPolynomial (Fin (r + 1)) E, p.IsHomogeneous N ∧
      ∀ (R : Type) [CommRing R] [Algebra E R] (x : Fin (r + 1) → R), x b = 1 → aeval x p = aeval x q := by
  classical
  refine ⟨∑ j ∈ Finset.range (q.totalDegree + 1), X b ^ (N - j) * homogeneousComponent j q, ?_, ?_⟩
  · apply IsHomogeneous.sum
    intro j hj
    have h_le_4657 : j ≤ N := le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hN
    have := ((isHomogeneous_X E b).pow (N - j)).mul (homogeneousComponent_isHomogeneous j q)
    rwa [one_mul, Nat.sub_add_cancel h_le_4657] at this
  · intro R _ _ x hx
    conv_rhs => rw [← sum_homogeneousComponent q]
    simp [map_sum, hx]

namespace HomogeneousCoefficientSystem

theorem FieldValuedPoint.base_change_compatible_rep (P : ω.FieldValuedPoint L) : P.BaseChangeCompatibility P.1.rep := ⟨P.1.rep_nonzero, P.1.mk_rep⟩
theorem FieldValuedPoint.BaseChangeCompatibility.local_factor_congruence {P : ω.FieldValuedPoint L} {x} (h : P.BaseChangeCompatibility x) : x ≠ 0 := h.1
theorem FieldValuedPoint.BaseChangeCompatibility.smul {P : ω.FieldValuedPoint L} {x} (h : P.BaseChangeCompatibility x) {u : L} (hu : u ≠ 0) : P.BaseChangeCompatibility (u • x) := by
  obtain ⟨hx, hP⟩ := h
  refine ⟨smul_ne_zero hu hx, ?_⟩
  rw [← hP]
  exact (Projectivization.mk_eq_mk_iff' L _ _ _ _).2 ⟨u, rfl⟩
theorem FieldValuedPoint.BaseChangeCompatibility.exists_nonzero_smul_of_common_image {P : ω.FieldValuedPoint L} {x y} (h : P.BaseChangeCompatibility x) (h' : P.BaseChangeCompatibility y) : ∃ u : L, u ≠ 0 ∧ y = u • x := by
  obtain ⟨hx, hP⟩ := h
  obtain ⟨hy, hQ⟩ := h'
  obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' L y x hy hx).1 (hQ.trans hP.symm)
  refine ⟨a, ?_, ha.symm⟩
  rintro rfl
  exact hy (by rw [← ha, zero_smul])
theorem FieldValuedPoint.BaseChangeCompatibility.ext {P Q : ω.FieldValuedPoint L} {x} (h : P.BaseChangeCompatibility x) (h' : Q.BaseChangeCompatibility x) : P = Q :=
  Subtype.ext (h.2.symm.trans h'.2)
theorem FieldValuedPoint.BaseChangeCompatibility.interior_of_base_change {P : ω.FieldValuedPoint L} {x} (h : P.BaseChangeCompatibility x) : Interior_1 ω.Λ x := by
  obtain ⟨u, hu, hx⟩ := FieldValuedPoint.BaseChangeCompatibility.exists_nonzero_smul_of_common_image (FieldValuedPoint.base_change_compatible_rep P) h
  obtain ⟨o, ho, h0⟩ := P.2.2
  exact ⟨o, ho, by rw [hx, Pi.smul_apply, smul_eq_mul]; exact mul_ne_zero hu h0⟩
omit [Algebra k E] in
private theorem homogeneous_aeval_eq_zero_iff [Algebra E L] {P : ω.FieldValuedPoint L} {x} (h : P.BaseChangeCompatibility x)
    {q : MvPolynomial (Fin (r + 1)) E} {e : ℕ} (hq : q.IsHomogeneous e) :
    aeval P.1.rep q = 0 ↔ aeval x q = 0 := by
  obtain ⟨u, hu, hx⟩ := FieldValuedPoint.BaseChangeCompatibility.exists_nonzero_smul_of_common_image h (FieldValuedPoint.base_change_compatible_rep P)
  rw [hx, aeval_smul_of_is_homogeneous hq, mul_eq_zero, or_iff_right (pow_ne_zero _ hu)]

theorem FieldValuedPoint.BaseChangeCompatibility.polynomial_window_estimate (hρ : Homogeneous_1 ρ) {P : ω.FieldValuedPoint L} {x} (h : P.BaseChangeCompatibility x) (i : ι) :
    aeval x (ρ i) = 0 := by
  obtain ⟨e, he⟩ := hρ i
  exact (homogeneous_aeval_eq_zero_iff h he).1 (P.2.1 i)
theorem FieldValuedPoint.exists_point_of_homogeneous_zero (hρ : Homogeneous_1 ρ) {x : Fin (r + 1) → L} (h : ∀ i, aeval x (ρ i) = 0)
    (hx : Interior_1 ω.Λ x) : ∃ P : ω.FieldValuedPoint L, P.BaseChangeCompatibility x := by
  have hx0 : x ≠ 0 := by
    obtain ⟨o, -, ho⟩ := hx
    exact fun h0 => ho (by simp [h0])
  obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' L (Projectivization.mk L x hx0).rep x
    (Projectivization.mk L x hx0).rep_nonzero hx0).1 (Projectivization.mk L x hx0).mk_rep
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact (Projectivization.mk L x hx0).rep_nonzero (by rw [← ha, zero_smul])
  refine ⟨⟨Projectivization.mk L x hx0, fun i => ?_, ?_⟩, hx0, rfl⟩
  · obtain ⟨e, he⟩ := hρ i
    rw [← ha, aeval_smul_of_is_homogeneous he, h i, mul_zero]
  · obtain ⟨o, ho, h0⟩ := hx
    exact ⟨o, ho, by rw [← ha, Pi.smul_apply, smul_eq_mul]; exact mul_ne_zero ha0 h0⟩
theorem FieldValuedPoint.exists_compatible_coordinates (hρ : Homogeneous_1 ρ) (P : ω.FieldValuedPoint L) : ∃ o x, ω.projective_chart_condition_1 o x ∧ P.BaseChangeCompatibility x := by
  obtain ⟨o, ho, h0⟩ := P.2.2
  have h := FieldValuedPoint.BaseChangeCompatibility.smul (FieldValuedPoint.base_change_compatible_rep P) (inv_ne_zero h0)
  exact ⟨o, _, ⟨ho, by simp [h0], FieldValuedPoint.BaseChangeCompatibility.polynomial_window_estimate hρ h⟩, h⟩
omit [Algebra k E] in
theorem FieldValuedPoint.BaseChangeCompatibility.affine_ratio_cover_compatibility [Algebra E L] {σ : ι' → MvPolynomial (Fin (r + 1)) E} (hσ : Homogeneous_1 σ)
    {P : ω.FieldValuedPoint L} {x} (h : P.BaseChangeCompatibility x) : P.power_series_evaluation_condition σ ↔ ∀ i, aeval x (σ i) = 0 :=
  forall_congr' fun i => homogeneous_aeval_eq_zero_iff h (hσ i).choose_spec

private theorem differential_value_eq_log_value (hρ : Homogeneous_1 ρ) {o} {x y : Fin (r + 1) → L} (ho : ω.projective_chart_condition_1 o x)
    {u : L} (hu : u ≠ 0) (hy : y = u • x) {b} (hb : y b ≠ 0) (a : Fin ω.g) (D : Derivation k L L) :
    ω.value_1 a o x D = logValue_1 ω.M (ω.c a b) (ω.Λ b) b y (fun l => D (y l)) := by
  subst hy
  have hx0 : x ≠ 0 := by
    rintro rfl
    have := ho.2.1
    simp at this
  have hy : ∀ i, aeval (u • x) (ρ i) = 0 := fun i => by
    obtain ⟨e, he⟩ := hρ i
    rw [aeval_smul_of_is_homogeneous he, ho.2.2 i, mul_zero]
  have hyI : Interior_1 ω.Λ (u • x) := ⟨o, ho.1, by simp [ho.2.1, hu]⟩
  have hyo : (u • x) o ≠ 0 := by simp [ho.2.1, hu]
  rw [ω.glue L (u • x) _ (derivation_tangent (smul_ne_zero hu hx0) hy D) hyI a b o hb hyo]
  have h_loc_1568 := ω.split_coordinate_poly L x ho.2.2 ⟨o, ho.1, by simp [ho.2.1]⟩ a o (by simp [ho.2.1])
  have hc : ∀ l, aeval (u • x) (ω.c a o l) = u ^ ω.M * aeval x (ω.c a o l) := fun l =>
    aeval_smul_of_is_homogeneous (ω.homogeneous a o l) u x
  simp only [logValue_1, ho.1, Finset.notMem_empty, ite_false, mul_one, ho.2.1, one_pow, div_one] at h_loc_1568
  simp only [logValue_1, HomogeneousCoefficientSystem.value_1, ho.1, Finset.notMem_empty, ite_false, mul_one, hc, Pi.smul_apply, smul_eq_mul,
    Derivation.leibniz, ho.2.1]
  rw [eq_div_iff (pow_ne_zero _ hu)]
  have key : ∀ l, u ^ ω.M * aeval x (ω.c a o l) * (u * D (x l) + x l * D u) =
      u ^ (ω.M + 1) * (aeval x (ω.c a o l) * D (x l)) + u ^ ω.M * D u * (aeval x (ω.c a o l) * x l) :=
    fun l => by ring
  simp only [key, Finset.sum_add_distrib, ← Finset.mul_sum, h_loc_1568, mul_zero, add_zero]
  ring

theorem differential_value_independent_of_chart (hρ : Homogeneous_1 ρ) {P : ω.FieldValuedPoint L} {x y o o'} (hx : P.BaseChangeCompatibility x) (hy : P.BaseChangeCompatibility y)
    (ho : ω.projective_chart_condition_1 o x) (ho' : ω.projective_chart_condition_1 o' y) (a : Fin ω.g) (D : Derivation k L L) :
    ω.value_1 a o x D = ω.value_1 a o' y D := by
  obtain ⟨u, hu, hyx⟩ := FieldValuedPoint.BaseChangeCompatibility.exists_nonzero_smul_of_common_image hx hy
  rw [differential_value_eq_log_value hρ ho hu hyx (by rw [ho'.2.1]; exact one_ne_zero)]
  simp [logValue_1, HomogeneousCoefficientSystem.value_1, ho'.1, ho'.2.1]

theorem value_eq_affine_derivative_sum (hρ : Homogeneous_1 ρ) {o} {x : Fin (r + 1) → L} (ho : ω.projective_chart_condition_1 o x) {b} (hb : x b ≠ 0)
    (a : Fin ω.g) (D : Derivation k L L) : ω.value_1 a o x D =
      ∑ l, aeval (fun j => x j / x b) (ω.c a b l) *
        (if l ∈ ω.Λ b then D (x l / x b) / (x l / x b) else D (x l / x b)) := by
  rw [differential_value_eq_log_value hρ ho (inv_ne_zero hb) (y := fun j => x j / x b) (b := b)
    (funext fun j => by simp [div_eq_inv_mul]) (by simp [hb])]
  simp only [logValue_1, div_self hb, one_pow, div_one]
  refine Finset.sum_congr rfl fun l _ => ?_
  split_ifs <;> ring

def FieldValuedPoint.Specialises_1 (E : Type) [Field E] [Algebra E K] [Algebra E L] (P : ω.FieldValuedPoint K) (p : ω.FieldValuedPoint L) : Prop :=
  ∀ (q : MvPolynomial (Fin (r + 1)) E) (e : ℕ), q.IsHomogeneous e → aeval P.1.rep q = 0 → aeval p.1.rep q = 0

omit [Algebra k E] in
theorem FieldValuedPoint.specialises_iff_vanishing [Algebra E K] [Algebra E L] {P : ω.FieldValuedPoint K} {p : ω.FieldValuedPoint L} {ξ x b} (hP : P.BaseChangeCompatibility ξ)
    (hp : p.BaseChangeCompatibility x) (hξ : ξ b = 1) (hx : x b = 1) :
    P.Specialises_1 E p ↔ ∀ q : MvPolynomial (Fin (r + 1)) E, aeval ξ q = 0 → aeval x q = 0 := by
  constructor
  · intro h q hq
    obtain ⟨q', hq', exi_115⟩ := exists_homogenization_of_total_degree_le q b _ le_rfl
    rw [← exi_115 L x hx]
    refine (homogeneous_aeval_eq_zero_iff hp hq').1 (h q' _ hq' ((homogeneous_aeval_eq_zero_iff hP hq').2 ?_))
    rw [exi_115 K ξ hξ, hq]
  · intro h q e hq h0
    exact (homogeneous_aeval_eq_zero_iff hp hq).2 (h q ((homogeneous_aeval_eq_zero_iff hP hq).1 h0))

omit [Algebra k E] in
theorem FieldValuedPoint.Specialises_1.local_factor_congruence [Algebra E K] [Algebra E L] {P : ω.FieldValuedPoint K} {p : ω.FieldValuedPoint L} {ξ x b}
    (h : P.Specialises_1 E p) (hP : P.BaseChangeCompatibility ξ) (hp : p.BaseChangeCompatibility x) (hx : x b ≠ 0) : ξ b ≠ 0 := by
  intro hξ
  have := (homogeneous_aeval_eq_zero_iff hp (isHomogeneous_X E b)).1
    (h (X b) 1 (isHomogeneous_X E b) ((homogeneous_aeval_eq_zero_iff hP (isHomogeneous_X E b)).2 (by simp [hξ])))
  exact hx (by simpa using this)

theorem FieldValuedPoint.exists_point_base_change (hρ : Homogeneous_1 ρ) (f : L →ₐ[k] L') {P : ω.FieldValuedPoint L} {x} (h : P.BaseChangeCompatibility x) :
    ∃ Q : ω.FieldValuedPoint L', Q.BaseChangeCompatibility fun l => f (x l) := by
  refine FieldValuedPoint.exists_point_of_homogeneous_zero hρ (fun i => ?_) ?_
  · rw [aeval_alg_hom_apply, FieldValuedPoint.BaseChangeCompatibility.polynomial_window_estimate hρ h i, map_zero]
  · obtain ⟨o, ho, h0⟩ := FieldValuedPoint.BaseChangeCompatibility.interior_of_base_change h
    exact ⟨o, ho, (map_ne_zero f).2 h0⟩

def FieldValuedPoint.exists_chart_for_parameter_fiber (hρ : Homogeneous_1 ρ) (P : ω.FieldValuedPoint L) : Fin (r + 1) :=
  Classical.choose (FieldValuedPoint.exists_compatible_coordinates hρ P)

def FieldValuedPoint.homogeneous_point_coordinates (hρ : Homogeneous_1 ρ) (P : ω.FieldValuedPoint L) :
    Fin (r + 1) → L :=
  Classical.choose (Classical.choose_spec (FieldValuedPoint.exists_compatible_coordinates hρ P))

theorem FieldValuedPoint.homogeneous_coordinates_compatible (hρ : Homogeneous_1 ρ) (P : ω.FieldValuedPoint L) :
    ω.projective_chart_condition_1 (P.exists_chart_for_parameter_fiber hρ) (P.homogeneous_point_coordinates hρ) ∧ P.BaseChangeCompatibility (P.homogeneous_point_coordinates hρ) :=
  Classical.choose_spec (Classical.choose_spec (FieldValuedPoint.exists_compatible_coordinates hρ P))

namespace CompleteProjectiveAdditionLaws
variable (G : ω.CompleteProjectiveAdditionLaws) (hρ : Homogeneous_1 ρ)

def map_field_valued_point (hρ : Homogeneous_1 ρ) (f : L →ₐ[k] L') (P : G.FieldValuedPoint L) : G.FieldValuedPoint L' :=
  Classical.choose (FieldValuedPoint.exists_point_base_change hρ f (FieldValuedPoint.base_change_compatible_rep P))

theorem base_change_compatible_map (hρ : Homogeneous_1 ρ) (f : L →ₐ[k] L') {P : G.FieldValuedPoint L} {x} (h : P.BaseChangeCompatibility x) :
    (map_field_valued_point G hρ f P).BaseChangeCompatibility fun l => f (x l) := by
  obtain ⟨u, hu, rfl⟩ := FieldValuedPoint.BaseChangeCompatibility.exists_nonzero_smul_of_common_image (FieldValuedPoint.base_change_compatible_rep P) h
  have := FieldValuedPoint.BaseChangeCompatibility.smul (Classical.choose_spec (FieldValuedPoint.exists_point_base_change hρ f (FieldValuedPoint.base_change_compatible_rep P)))
    ((map_ne_zero f).2 hu)
  have h_loc_24996 : (fun l => f ((u • P.1.rep) l)) = f u • fun l => f (P.1.rep l) := by
    funext l
    simp
  rw [h_loc_24996]
  exact this

theorem polynomial_transform_sub (hρ : Homogeneous_1 ρ) (f : L →ₐ[k] L') (P Q : G.FieldValuedPoint L) :
    map_field_valued_point G hρ f (P - Q) = map_field_valued_point G hρ f P - map_field_valued_point G hρ f Q := by
  obtain ⟨j, l, hjl⟩ := G.complete L P Q _ _ (FieldValuedPoint.base_change_compatible_rep P) (FieldValuedPoint.base_change_compatible_rep Q)
  have h1 := base_change_compatible_map G hρ f (G.sound L P Q _ _ (FieldValuedPoint.base_change_compatible_rep P) (FieldValuedPoint.base_change_compatible_rep Q) j l hjl)
  have eva_108 : aeval (Sum.elim (fun l => f (P.1.rep l)) fun l => f (Q.1.rep l)) (G.law j l) ≠ 0 := by
    rw [aeval_sum_elim_map]
    exact (map_ne_zero f).2 hjl
  have h2 := G.sound L' (map_field_valued_point G hρ f P) (map_field_valued_point G hρ f Q) _ _ (base_change_compatible_map G hρ f (FieldValuedPoint.base_change_compatible_rep P))
    (base_change_compatible_map G hρ f (FieldValuedPoint.base_change_compatible_rep Q)) j l eva_108
  simp only [aeval_sum_elim_map] at h2
  exact FieldValuedPoint.BaseChangeCompatibility.ext h1 h2


def map (hρ : Homogeneous_1 ρ) (f : L →ₐ[k] L') : G.FieldValuedPoint L →+ G.FieldValuedPoint L' :=
  AddMonoidHom.ofMapSub (G.map_field_valued_point hρ f) (G.polynomial_transform_sub hρ f)
theorem base_change_compatibility_map (f : L →ₐ[k] L') {P : G.FieldValuedPoint L} {x} (h : P.BaseChangeCompatibility x) : (G.map hρ f P).BaseChangeCompatibility fun l => f (x l) :=
  base_change_compatible_map G hρ f h
theorem ring_map_comp_compatible (f : L →ₐ[k] L') (f' : L' →ₐ[k] L'') (P : G.FieldValuedPoint L) :
    G.map hρ f' (G.map hρ f P) = G.map hρ (f'.comp f) P :=
  FieldValuedPoint.BaseChangeCompatibility.ext (base_change_compatibility_map G hρ f' (base_change_compatibility_map G hρ f (FieldValuedPoint.base_change_compatible_rep P))) (base_change_compatibility_map G hρ (f'.comp f) (FieldValuedPoint.base_change_compatible_rep P))
theorem map_injective_1 (f : L →ₐ[k] L') : Function.Injective (G.map hρ f) := by
  intro P Q hPQ
  have hinj : Function.Injective f := f.toRingHom.injective
  have h1 := base_change_compatibility_map G hρ f (FieldValuedPoint.base_change_compatible_rep P)
  have h2 := base_change_compatibility_map G hρ f (FieldValuedPoint.base_change_compatible_rep Q)
  rw [hPQ] at h1
  obtain ⟨u, hu, hu'⟩ := FieldValuedPoint.BaseChangeCompatibility.exists_nonzero_smul_of_common_image h2 h1
  obtain ⟨o, -, ho⟩ := FieldValuedPoint.BaseChangeCompatibility.interior_of_base_change (FieldValuedPoint.base_change_compatible_rep Q)
  have hfo : f (Q.1.rep o) ≠ 0 := (map_ne_zero f).2 ho
  have hc : P.1.rep = (P.1.rep o / Q.1.rep o) • Q.1.rep := funext fun l => by
    rw [Pi.smul_apply, smul_eq_mul]
    apply hinj
    have e1 := congrFun hu' l
    have e2 := congrFun hu' o
    simp only [Pi.smul_apply, smul_eq_mul] at e1 e2
    rw [map_mul, map_div₀, e1, e2, mul_div_cancel_right₀ _ hfo]
  have hc0 : P.1.rep o / Q.1.rep o ≠ 0 := fun h0 => P.1.rep_nonzero (by rw [hc, h0, zero_smul])
  exact FieldValuedPoint.BaseChangeCompatibility.ext (by rw [← hc]; exact FieldValuedPoint.base_change_compatible_rep P) (FieldValuedPoint.BaseChangeCompatibility.smul (FieldValuedPoint.base_change_compatible_rep Q) hc0)
theorem mem_map_range_iff_coeff_mem (f : L →ₐ[k] L') {P : G.FieldValuedPoint L'} {x b} (h : P.BaseChangeCompatibility x) (hb : x b = 1) :
    P ∈ (G.map hρ f).range ↔ ∀ l, x l ∈ f.range := by
  have hinj : Function.Injective f := f.toRingHom.injective
  constructor
  · rintro ⟨Q, rfl⟩ l
    obtain ⟨u, hu, hx⟩ := FieldValuedPoint.BaseChangeCompatibility.exists_nonzero_smul_of_common_image (base_change_compatibility_map G hρ f (FieldValuedPoint.base_change_compatible_rep Q)) h
    have e1 := congrFun hx l
    have e2 := congrFun hx b
    simp only [Pi.smul_apply, smul_eq_mul, hb] at e1 e2
    have hfb : f (Q.1.rep b) ≠ 0 := fun h0 => by
      rw [h0, mul_zero] at e2
      exact one_ne_zero e2
    refine ⟨Q.1.rep l / Q.1.rep b, ?_⟩
    change f (Q.1.rep l / Q.1.rep b) = x l
    rw [map_div₀, e1, div_eq_iff hfb]
    linear_combination (f (Q.1.rep l)) * e2
  · intro hr
    choose w hw using hr
    have hxw : (fun l => f (w l)) = x := funext hw
    obtain ⟨Q, hQ⟩ := FieldValuedPoint.exists_point_of_homogeneous_zero (ω := ω) hρ (x := w)
      (fun i => hinj (by rw [← aeval_alg_hom_apply, hxw, FieldValuedPoint.BaseChangeCompatibility.polynomial_window_estimate hρ h i, map_zero]))
      (by
        obtain ⟨o, ho, h0⟩ := FieldValuedPoint.BaseChangeCompatibility.interior_of_base_change h
        exact ⟨o, ho, fun h1 => h0 (by rw [← hw o, h1, map_zero])⟩)
    exact ⟨Q, FieldValuedPoint.BaseChangeCompatibility.ext (base_change_compatibility_map G hρ f hQ) (by rw [hxw]; exact h)⟩

def gram_form_eq_quadratic_of_sum (hρ : Homogeneous_1 ρ) (a : Fin ω.g) (D : Derivation k L L) : G.FieldValuedPoint L →+ L :=
  AddMonoidHom.ofMapSub (fun P => ω.value_1 a (P.exists_chart_for_parameter_fiber hρ) (P.homogeneous_point_coordinates hρ) D) fun P Q =>
    G.invariant L P Q _ _ _ _ _ _ (P.homogeneous_coordinates_compatible hρ).2 (Q.homogeneous_coordinates_compatible hρ).2
      ((P - Q).homogeneous_coordinates_compatible hρ).2 (P.homogeneous_coordinates_compatible hρ).1 (Q.homogeneous_coordinates_compatible hρ).1
      ((P - Q).homogeneous_coordinates_compatible hρ).1 a D
theorem sum_assignment_terms (a : Fin ω.g) (D : Derivation k L L) {P : G.FieldValuedPoint L} {o x} (h : P.BaseChangeCompatibility x) (ho : ω.projective_chart_condition_1 o x) :
    G.gram_form_eq_quadratic_of_sum hρ a D P = ω.value_1 a o x D :=
  differential_value_independent_of_chart hρ (P.homogeneous_coordinates_compatible hρ).2 h (P.homogeneous_coordinates_compatible hρ).1 ho a D
theorem base_change_of_compatible_maps (f : L →ₐ[k] L') (a : Fin ω.g) (D : Derivation k L L) (D' : Derivation k L' L')
    (h : ∀ t, D' (f t) = f (D t)) (P : G.FieldValuedPoint L) : G.gram_form_eq_quadratic_of_sum hρ a D' (G.map hρ f P) = f (G.gram_form_eq_quadratic_of_sum hρ a D P) := by
  obtain ⟨o, x, ho, hx⟩ := FieldValuedPoint.exists_compatible_coordinates hρ P
  have hfo : ω.projective_chart_condition_1 o fun l => f (x l) :=
    ⟨ho.1, show f (x o) = 1 by rw [ho.2.1, map_one], fun i => by rw [aeval_alg_hom_apply, ho.2.2 i, map_zero]⟩
  rw [sum_assignment_terms G hρ a D' (base_change_compatibility_map G hρ f hx) hfo, sum_assignment_terms G hρ a D hx ho]
  simp only [HomogeneousCoefficientSystem.value_1, h, aeval_alg_hom_apply, map_sum, map_mul]

theorem base_change_compatibility_1 {A : Type} [CommRing A] [Algebra k A] (i : A →ₐ[k] K) (hi : Function.Injective i)
    (φ : A →ₐ[k] L) {P Q : G.FieldValuedPoint K} {p q : G.FieldValuedPoint L} (x y : Fin (r + 1) → A) (hP : P.BaseChangeCompatibility fun l => i (x l))
    (hQ : Q.BaseChangeCompatibility fun l => i (y l)) (hp : p.BaseChangeCompatibility fun l => φ (x l)) (hq : q.BaseChangeCompatibility fun l => φ (y l)) :
    ∃ z : Fin (r + 1) → A, (P - Q).BaseChangeCompatibility (fun l => i (z l)) ∧ (p - q).BaseChangeCompatibility fun l => φ (z l) := by
  obtain ⟨j, l, hjl⟩ := G.complete L p q _ _ hp hq
  refine ⟨fun l => aeval (Sum.elim x y) (G.law j l), ?_, ?_⟩
  · have eva_108 : aeval (Sum.elim (fun l => i (x l)) fun l => i (y l)) (G.law j l) ≠ 0 := by
      rw [aeval_sum_elim_map]
      intro h0
      apply hjl
      rw [aeval_sum_elim_map, (map_eq_zero_iff i hi).1 h0, map_zero]
    have := G.sound K P Q _ _ hP hQ j l eva_108
    simp only [aeval_sum_elim_map] at this
    exact this
  · have := G.sound L p q _ _ hp hq j l hjl
    simp only [aeval_sum_elim_map] at this
    exact this

private theorem aeval_sum_elim_constants {T : Type} [CommRing T] [Algebra k T] [Algebra E T] [IsScalarTower k E T]
    (t : Fin (r + 1) → T) (c : Fin (r + 1) → E) (p : MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k) :
    aeval t (aeval (Sum.elim X fun m => C (c m)) p : MvPolynomial (Fin (r + 1)) E) =
      aeval (Sum.elim t fun m => IsScalarTower.toAlgHom k E T (c m)) p := by
  have := aeval_alg_hom_apply ((aeval t).restrictScalars k : MvPolynomial (Fin (r + 1)) E →ₐ[k] T)
    (Sum.elim X fun m => C (c m)) p
  have h_loc_24996 : (fun l => ((aeval t).restrictScalars k : MvPolynomial (Fin (r + 1)) E →ₐ[k] T)
      (Sum.elim X (fun m => C (c m)) l)) = Sum.elim t fun m => IsScalarTower.toAlgHom k E T (c m) := by
    funext s
    cases s <;> simp
  rw [h_loc_24996, AlgHom.restrictScalars_apply] at this
  exact this.symm

theorem specializes_sub_map [Algebra E K] [Algebra E L] [IsScalarTower k E K] [IsScalarTower k E L] {P : G.FieldValuedPoint K}
    {p : G.FieldValuedPoint L} (h : P.Specialises_1 E p) (c : G.FieldValuedPoint E) :
    (P - G.map hρ (IsScalarTower.toAlgHom k E K) c).Specialises_1 E (p - G.map hρ (IsScalarTower.toAlgHom k E L) c) := by
  have h_le_8713 := base_change_compatibility_map G hρ (IsScalarTower.toAlgHom k E K) (FieldValuedPoint.base_change_compatible_rep c)
  have extension_size_le := base_change_compatibility_map G hρ (IsScalarTower.toAlgHom k E L) (FieldValuedPoint.base_change_compatible_rep c)
  obtain ⟨b, x, ⟨-, hxb, -⟩, hpx⟩ := FieldValuedPoint.exists_compatible_coordinates hρ p
  have hPb : P.1.rep b ≠ 0 :=
    FieldValuedPoint.Specialises_1.local_factor_congruence h (FieldValuedPoint.base_change_compatible_rep P) hpx (by rw [hxb]; exact one_ne_zero)
  have h_loc_17812 : P.BaseChangeCompatibility ((P.1.rep b)⁻¹ • P.1.rep) := FieldValuedPoint.BaseChangeCompatibility.smul (FieldValuedPoint.base_change_compatible_rep P) (inv_ne_zero hPb)
  have hS := (FieldValuedPoint.specialises_iff_vanishing h_loc_17812 hpx (by simp [hPb]) hxb).1 h
  obtain ⟨j, analytic_at_of_local_condition, hjl⟩ := G.complete L p _ _ _ hpx extension_size_le
  have eva_108 : aeval (Sum.elim ((P.1.rep b)⁻¹ • P.1.rep)
      fun m => IsScalarTower.toAlgHom k E K (c.1.rep m)) (G.law j analytic_at_of_local_condition) ≠ 0 := by
    rw [← aeval_sum_elim_constants]
    intro h0
    exact hjl (by rw [← aeval_sum_elim_constants]; exact hS _ h0)
  have hPz := G.sound K P _ _ _ h_loc_17812 h_le_8713 j analytic_at_of_local_condition eva_108
  have hpz := G.sound L p _ _ _ hpx extension_size_le j analytic_at_of_local_condition hjl
  intro q e hq h0
  have h_loc_23187 := (homogeneous_aeval_eq_zero_iff hPz hq).1 h0
  refine (homogeneous_aeval_eq_zero_iff hpz hq).2 ?_
  have := hS (bind₁ (fun l => (aeval (Sum.elim X fun m => C (c.1.rep m)) (G.law j l) :
    MvPolynomial (Fin (r + 1)) E)) q) (by rw [aeval_bind₁]; simpa only [aeval_sum_elim_constants] using h_loc_23187)
  rw [aeval_bind₁] at this
  simpa only [aeval_sum_elim_constants] using this

end CompleteProjectiveAdditionLaws
end HomogeneousCoefficientSystem
end Corollaries_1.LogCotangent_1
