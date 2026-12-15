import P.PolynomialExpressionBoundMapOfMonomial_M31974

section

noncomputable section
namespace ExplicitBounds_1.NumberFieldPolynomials_7.FiltrationBreakpoints
open MvPolynomial Ari_102.Pri_101.PolynomialElimination_2

variable {p : ℕ} {m : ℕ}

private lemma multi_index_weight_pos [Fact p.Prime] {σ : Type} (v : RelationTerm fun _ : σ => m + 1) :
    0 < relation_term_weight_2 p m v.1.2 :=
  Nat.mul_pos (pow_pos (Fact.out : p.Prime).pos _) (by have h := v.2; dsimp only at h; omega)

private lemma frame_bounds_of_le {σ S : Type} [CommRing S] {a b : ℕ} {P : Pol_101 S fun _ : σ => m + 1}
    (h : UniformSectionFrameBounds p m a P) (hb : b ≤ a) : UniformSectionFrameBounds p m b P :=
  fun d hd => hb.trans (h d hd)

private lemma uniform_section_bounds_add {σ S : Type} [CommRing S] {a : ℕ} {P R : Pol_101 S fun _ : σ => m + 1}
    (hP : UniformSectionFrameBounds p m a P) (hR : UniformSectionFrameBounds p m a R) : UniformSectionFrameBounds p m a (P + R) := by
  classical
  intro d hd
  rcases Finset.mem_union.1 (MvPolynomial.support_add hd) with h | h
  exacts [hP d h, hR d h]

private lemma uniform_section_bounds_sum {σ S α : Type} [CommRing S] {a : ℕ} (s : Finset α)
    (P : α → Pol_101 S fun _ : σ => m + 1) (h : ∀ i ∈ s, UniformSectionFrameBounds p m a (P i)) :
    UniformSectionFrameBounds p m a (∑ i ∈ s, P i) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro d hd; simp at hd
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact uniform_section_bounds_add (h i (Finset.mem_insert_self _ _))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private lemma section_frame_bounds_mul_1 {σ S : Type} [CommRing S] {a b : ℕ} {P R : Pol_101 S fun _ : σ => m + 1}
    (hP : UniformSectionFrameBounds p m a P) (hR : UniformSectionFrameBounds p m b R) : UniformSectionFrameBounds p m (a + b) (P * R) := by
  classical
  intro d hd
  obtain ⟨e, he, f, hf, rfl⟩ := Finset.mem_add.1 (MvPolynomial.support_mul P R hd)
  rw [map_add]
  exact Nat.add_le_add (hP e he) (hR f hf)

private lemma monomial_frame_weight_bound {σ S : Type} [CommRing S] (d : Mat_100 fun _ : σ => m + 1) (r : S) :
    UniformSectionFrameBounds p m (Finsupp.weight (fun v => relation_term_weight_2 p m v.1.2) d) (monomial d r) := by
  intro e he
  rw [Finset.mem_singleton.1 (MvPolynomial.support_monomial_subset he)]

private lemma weighted_fiber_sum_eq_zero {σ S : Type} [CommRing S] {w : ℕ} {P : Pol_101 S fun _ : σ => m + 1}
    (h : UniformSectionFrameBounds p m (w + 1) P) : weighted_sum_on_count_fibre p m w P = 0 := by
  ext d
  simp only [weighted_sum_on_count_fibre, coeff_weightedHomogeneousComponent]
  split_ifs with hd
  · by_contra hc
    have := h d (MvPolynomial.mem_support_iff.2 (fun h' => hc (by simpa using h')))
    omega
  · simp

private lemma frame_bound_of_constant_zero [Fact p.Prime] {σ S : Type} [CommRing S]
    {P : Pol_101 S fun _ : σ => m + 1} (h : constantCoeff P = 0) : UniformSectionFrameBounds p m 1 P := by
  classical
  intro d hd
  have has_matrix_derivative_at_ratio : d ≠ 0 := by
    rintro rfl
    exact (MvPolynomial.mem_support_iff.1 hd) (by rw [← constantCoeff_eq]; exact h)
  obtain ⟨v, wed_100⟩ := Finsupp.ne_iff.1 has_matrix_derivative_at_ratio
  rw [Finsupp.weight_apply, Finsupp.sum]
  have hv' : v ∈ d.support := Finsupp.mem_support_iff.2 wed_100
  refine le_trans ?_ (Finset.single_le_sum (f := fun i => d i • relation_term_weight_2 p m i.1.2)
    (fun _ _ => Nat.zero_le _) hv')
  simp only [smul_eq_mul]
  exact Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero wed_100 (multi_index_weight_pos v).ne')

private lemma constant_coeff_eq_zero {σ S : Type} [CommRing S] {P : Pol_101 S fun _ : σ => m + 1}
    (h : UniformSectionFrameBounds p m 1 P) : constantCoeff P = 0 := by
  rw [constantCoeff_eq]
  by_contra hc
  have := h 0 (MvPolynomial.mem_support_iff.2 hc)
  simp at this

private lemma section_bounds_rename {σ τ S : Type} [CommRing S] {a : ℕ}
    (R : (RelationTerm fun _ : σ => m + 1) → RelationTerm fun _ : τ => m + 1) (hR : ∀ v, (R v).1.2 = v.1.2)
    {P : Pol_101 S fun _ : σ => m + 1} (h : UniformSectionFrameBounds p m a P) : UniformSectionFrameBounds p m a (rename R P) := by
  classical
  rw [P.as_sum, map_sum]
  refine uniform_section_bounds_sum _ _ fun d hd => ?_
  rw [rename_monomial]
  refine frame_bounds_of_le (monomial_frame_weight_bound _ _) ((h d hd).trans (le_of_eq ?_))
  rw [Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum_mapDomain_index (by simp)
    (by intros; simp [add_mul])]
  simp [hR]

private lemma frobenius_substitution_x {ι κ S : Type} [Fintype κ] [CommRing S] (J : ι → κ → S)
    (v : RelationTerm fun _ : ι => m + 1) :
    polynomial_expression_bound_map_of_monomials p m J (X v) =
      ∑ k, C (J v.1.1 k ^ p ^ v.1.2) * X (⟨(k, v.1.2), v.2⟩ : RelationTerm fun _ : κ => m + 1) :=
  aeval_X _ _

private lemma substitution_const {ι κ S : Type} [Fintype κ] [CommRing S] (J : ι → κ → S) (a : S) :
    polynomial_expression_bound_map_of_monomials p m J (C a : Pol_101 S fun _ : ι => m + 1) = C a := by
  unfold polynomial_expression_bound_map_of_monomials
  rw [aeval_C, algebraMap_eq]

private lemma expand_scalar_mul_variable {ι κ S : Type} [Fintype κ] [CommRing S] (J : ι → κ → S) (a : S)
    (v : RelationTerm fun _ : ι => m + 1) :
    polynomial_expression_bound_map_of_monomials p m J (C a * X v) =
      ∑ k, C a * (C (J v.1.1 k ^ p ^ v.1.2) * X (⟨(k, v.1.2), v.2⟩ : RelationTerm fun _ : κ => m + 1)) := by
  rw [map_mul, substitution_const, frobenius_substitution_x, Finset.mul_sum]
  rfl

private lemma map_linear_fraction_generators_1 {ι κ S S' : Type} [Fintype κ] [CommRing S] [CommRing S'] (f : S →+* S')
    (A : ι → κ → S) (P : Pol_101 S fun _ : ι => m + 1) :
    (polynomial_expression_bound_map_of_monomials p m A P).map f = polynomial_expression_bound_map_of_monomials p m (fun l k => f (A l k)) (P.map f) := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [substitution_const, MvPolynomial.map_C, MvPolynomial.map_C, substitution_const]
  | add P R hP hR => simp only [map_add, hP, hR]
  | mul_X P v hP =>
    simp only [map_mul, hP]
    refine congrArg _ ?_
    refine ((congrArg (map f) (frobenius_substitution_x A v)).trans ?_).trans
      (congrArg (polynomial_expression_bound_map_of_monomials p m fun l k => f (A l k)) (MvPolynomial.map_X f v)).symm
    rw [frobenius_substitution_x, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    refine (map_mul _ _ _).trans (congrArg₂ (· * ·) ?_ (MvPolynomial.map_X _ _))
    exact (MvPolynomial.map_C _ _).trans (congrArg C (map_pow _ _ _))

private lemma map_linear_fraction_generators [Fact p.Prime] {ι κ μ S : Type} [Fintype κ] [Fintype μ] [CommRing S]
    [CharP S p] (A : ι → κ → S) (B : κ → μ → S) (P : Pol_101 S fun _ : ι => m + 1) :
    polynomial_expression_bound_map_of_monomials p m B (polynomial_expression_bound_map_of_monomials p m A P) = polynomial_expression_bound_map_of_monomials p m (fun l a => ∑ k, A l k * B k a) P := by
  rw [← AlgHom.comp_apply]
  congr 1
  refine MvPolynomial.algHom_ext fun v => ?_
  rw [AlgHom.comp_apply, frobenius_substitution_x, frobenius_substitution_x, map_sum]
  refine (Finset.sum_congr rfl fun k _ =>
    expand_scalar_mul_variable B _ (⟨(k, v.1.2), v.2⟩ : RelationTerm fun _ : κ => m + 1)).trans ?_
  refine Finset.sum_comm.trans (Finset.sum_congr rfl fun a _ => ?_)
  simp only [sum_pow_char_pow, mul_pow, map_sum, map_mul]
  refine Eq.trans ?_ (Finset.sum_mul _ _ _).symm
  exact Finset.sum_congr rfl fun k _ => (mul_assoc _ _ _).symm

private def include_right_relation_term {σ τ : Type} (v : RelationTerm fun _ : τ => m + 1) : RelationTerm fun _ : σ ⊕ τ => m + 1 :=
  ⟨(Sum.inr v.1.1, v.1.2), v.2⟩

private def exists_independent_test_columns {ι κ S : Type} [DecidableEq ι] [CommRing S] (J : ι → κ → S) : ι → ι ⊕ κ → S :=
  fun l c => Sum.elim (fun l' => if l' = l then 1 else 0) (J l) c

private lemma polynomial_jet_compatibility_comp [Fact p.Prime] {ι κ S : Type} [Finite ι] [Fintype κ] [CommRing S]
    [CharP S p] (galois_double_theta_translate : polynomial_family_hypothesis_2) {x : WittCoordinateLift p ι S} {A B : ι → κ → S}
    {y y' : WittCoordinateLift p ι (Pol_101 S fun _ : κ => m + 1)} (hy : polynomial_jet_compatibility p m x A y) (hy' : polynomial_jet_compatibility p m 0 B y') :
    polynomial_jet_compatibility p m x (fun l k => A l k + B l k) (y + y') := by
  classical
  have := Fintype.ofFinite ι
  have hs : polynomial_jet_compatibility p m (Sum.elim x 0) (Sum.elim A B) (Sum.elim y y') := by
    rintro ⟨⟨l | l, j⟩, h⟩
    · have e : polynomial_expression_bound_map_of_monomials p m (Sum.elim A B) (X (⟨(Sum.inl l, j), h⟩ : RelationTerm fun _ : ι ⊕ ι => m + 1)) =
          polynomial_expression_bound_map_of_monomials p m A (X (⟨(l, j), h⟩ : RelationTerm fun _ : ι => m + 1)) :=
        (frobenius_substitution_x _ _).trans (frobenius_substitution_x A ⟨(l, j), h⟩).symm
      change UniformSectionFrameBounds _ _ _ (_ - _)
      rw [e]
      exact hy ⟨(l, j), h⟩
    · have e : polynomial_expression_bound_map_of_monomials p m (Sum.elim A B) (X (⟨(Sum.inr l, j), h⟩ : RelationTerm fun _ : ι ⊕ ι => m + 1)) =
          polynomial_expression_bound_map_of_monomials p m B (X (⟨(l, j), h⟩ : RelationTerm fun _ : ι => m + 1)) :=
        (frobenius_substitution_x _ _).trans (frobenius_substitution_x B ⟨(l, j), h⟩).symm
      change UniformSectionFrameBounds _ _ _ (_ - _)
      rw [e]
      exact hy' ⟨(l, j), h⟩
  have h := (galois_double_theta_translate p m S (ι ⊕ ι) κ (Sum.elim x 0) (Sum.elim A B)).2 (Sum.elim y y') hs ι
    (fun l => X (Sum.inl l) + X (Sum.inr l))
  convert h using 1
  · funext l
    simp
  · funext l k
    simp [Pi.single_apply, Fintype.sum_sum_type, apply_ite (fun z : WittVector p S => z.coeff 0),
      ite_mul]
  · funext l
    simp

private lemma witt_coordinate_constant_map [Fact p.Prime] {ι κ S : Type} [Finite ι] [Fintype κ] [CommRing S]
    [CharP S p] (galois_double_theta_translate : polynomial_family_hypothesis_2) (x : WittCoordinateLift p ι S) :
    polynomial_jet_compatibility p m x (fun _ _ => (0 : S)) (WittCoordinateLift.map C x : WittCoordinateLift p ι (Pol_101 S fun _ : κ => m + 1)) := by
  have := Fintype.ofFinite ι
  have h := (galois_double_theta_translate p m S ι κ x fun _ _ => 0).1
  convert h using 1
  funext l
  simp [WittCoordinateLift.map]

private lemma jet_compatibility_zero_identity [Fact p.Prime] {ι κ S : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [CommRing S] [CharP S p] (galois_double_theta_translate : polynomial_family_hypothesis_2) :
    polynomial_jet_compatibility p m (0 : WittCoordinateLift p ι S)
      (fun l c => Sum.elim (fun l' => if l' = l then (1 : S) else 0) (fun _ => 0) c)
      (fun l => exists_universal_support_polynomial p (fun _ : ι ⊕ κ => m + 1) S (Sum.inl l)) := by
  have h := (galois_double_theta_translate p m S ι (ι ⊕ κ) 0
    fun l c => Sum.elim (fun l' => if l' = l then (1 : S) else 0) (fun _ => 0) c).1
  convert h using 1
  funext l
  simp [Fintype.sum_sum_type, apply_ite, ite_mul]

private def sum_variable_embedding (K : Type) (ι : Type) {κ Ω : Type} [Field K] [Field Ω] [Algebra K Ω] :
    (Pol_101 Ω fun _ : κ => m + 1) →ₐ[K] Pol_101 Ω fun _ : ι ⊕ κ => m + 1 :=
  (rename (include_right_relation_term (σ := ι) (m := m))).restrictScalars K

private lemma jet_compatibility_extend_zero [Fact p.Prime] (K : Type) {ι κ Ω : Type} [Fintype ι] [Fintype κ]
    [Field K] [Field Ω] [Algebra K Ω] {x : WittCoordinateLift p ι Ω} {J : ι → κ → Ω}
    {x' : WittCoordinateLift p ι (Pol_101 Ω fun _ : κ => m + 1)}
    (h : polynomial_jet_compatibility p m x J x') :
    polynomial_jet_compatibility p m x (fun l c => Sum.elim (fun _ => 0) (J l) c)
      (WittCoordinateLift.map ((sum_variable_embedding (m := m) (κ := κ) (Ω := Ω) K ι : _ →ₐ[K] _) :
        (Pol_101 Ω fun _ : κ => m + 1) →+* Pol_101 Ω fun _ : ι ⊕ κ => m + 1) x') := by
  set φ := (sum_variable_embedding (m := m) (κ := κ) (Ω := Ω) K ι : _ →ₐ[K] _)
  have hφ : ∀ a : Ω, φ (C a) = C a := fun a => rename_C _ _
  have h_loc_6306 : ∀ w : RelationTerm fun _ : κ => m + 1, φ (X w) = X (include_right_relation_term w) := fun w => rename_X _ _
  intro v
  have e1 : WittVector.map (φ : (Pol_101 Ω fun _ : κ => m + 1) →+* Pol_101 Ω fun _ : ι ⊕ κ => m + 1)
        (x' v.1.1) - WittVector.map C (x v.1.1) =
      WittVector.map (φ : (Pol_101 Ω fun _ : κ => m + 1) →+* Pol_101 Ω fun _ : ι ⊕ κ => m + 1)
        (x' v.1.1 - WittVector.map C (x v.1.1)) := by
    rw [map_sub]
    congr 1
    refine WittVector.ext fun n => ?_
    simp only [WittVector.map_coeff]
    exact (hφ _).symm
  have hq : p ^ v.1.2 ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have e2 : polynomial_expression_bound_map_of_monomials p m (fun l c => Sum.elim (fun _ => (0 : Ω)) (J l) c) (X v) =
      φ (polynomial_expression_bound_map_of_monomials p m J (X v)) := by
    refine (frobenius_substitution_x _ _).trans (Eq.trans ?_ (congrArg φ (frobenius_substitution_x J v)).symm)
    simp only [Fintype.sum_sum_type, map_sum, Sum.elim_inl, Sum.elim_inr, zero_pow hq, map_zero]
    refine (congrArg₂ (· + ·) (Finset.sum_eq_zero fun _ _ => zero_mul _) rfl).trans
      ((zero_add _).trans ?_)
    exact Finset.sum_congr rfl fun k _ =>
      ((map_mul φ (C _) (X (⟨(k, v.1.2), v.2⟩ : RelationTerm fun _ : κ => m + 1))).trans
        (congrArg₂ (· * ·) (hφ _) (h_loc_6306 _))).symm
  change UniformSectionFrameBounds p m _ ((WittVector.map (φ : (Pol_101 Ω fun _ : κ => m + 1) →+* Pol_101 Ω fun _ : ι ⊕ κ => m + 1)
    (x' v.1.1) - WittVector.map C (x v.1.1)).coeff v.1.2 -
    polynomial_expression_bound_map_of_monomials p m (fun l c => Sum.elim (fun _ => (0 : Ω)) (J l) c) (X v))
  rw [e1, e2, WittVector.map_coeff, RingHom.coe_coe, ← map_sub]
  exact section_bounds_rename (include_right_relation_term (σ := ι)) (fun _ => rfl) (h v)

private lemma jet_compatibility_coordinate_transport [Fact p.Prime] {K ι κ Ω : Type} [Fintype κ] [Field K] [Field Ω]
    [Algebra K Ω] {x : WittCoordinateLift p ι Ω} {J : ι → κ → Ω} {x' : WittCoordinateLift p ι (Pol_101 Ω fun _ : κ => m + 1)}
    (h : polynomial_jet_compatibility p m x J x') (g : IntegralPolynomialModel.polynomial_coordinate_index K (m + 1) ι) :
    constantCoeff (ev K _ x' g) = ev K _ x g := by
  let φ : (Pol_101 Ω fun _ : κ => m + 1) →ₐ[K] Ω :=
    { (constantCoeff : (Pol_101 Ω fun _ : κ => m + 1) →+* Ω) with
      commutes' := fun r => by simp [MvPolynomial.algebraMap_apply] }
  have h_loc_18825 : ∀ a : Ω, φ (C a) = a := fun a => constantCoeff_C _ _
  refine (map_coordinate_eval φ x' g).trans
    (congrArg (fun e : IntegralPolynomialModel.polynomial_coordinate_index K (m + 1) ι →ₐ[K] Ω => e g) (ev_eq_of_truncate_eq fun l => ?_))
  have hz : ∀ v : RelationTerm fun _ : ι => m + 1,
      φ ((x' v.1.1 - WittVector.map C (x v.1.1)).coeff v.1.2) = 0 := by
    intro v
    have hE := constant_coeff_eq_zero (frame_bounds_of_le (h v) (by omega))
    rw [map_sub, sub_eq_zero] at hE
    refine hE.trans ?_
    rw [frobenius_substitution_x, map_sum]
    refine Finset.sum_eq_zero fun k _ => ?_
    exact (map_mul _ _ _).trans (mul_eq_zero_of_right _ (constantCoeff_X Ω _))
  have e : WittVector.map (φ : _ →+* Ω) (x' l) - x l =
      WittVector.map (φ : _ →+* Ω) (x' l - WittVector.map C (x l)) := by
    rw [map_sub]
    congr 1
    refine WittVector.ext fun n => ?_
    simp only [WittVector.map_coeff]
    exact (h_loc_18825 _).symm
  rw [← sub_eq_zero, ← map_sub]
  ext ⟨j, hj⟩
  rw [WittVector.coeff_truncate]
  simp only [WittCoordinateLift.map]
  rw [e, WittVector.map_coeff]
  simpa using hz ⟨(l, j), hj⟩

private lemma eval_universal_eq_rename {K Ω ι τ : Type} [Field K] [Field Ω] [Algebra K Ω]
    (e : ι → τ) (P : IntegralPolynomialModel.polynomial_coordinate_index K (m + 1) ι) :
    ev K _ (fun l => exists_universal_support_polynomial p (fun _ : τ => m + 1) Ω (e l)) P =
      rename (fun v : RelationTerm fun _ : ι => m + 1 => (⟨(e v.1.1, v.1.2), v.2⟩ : RelationTerm fun _ : τ => m + 1))
        (P.map (algebraMap K Ω)) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    refine (AlgHom.commutes _ a).trans ?_
    rw [MvPolynomial.map_C, rename_C, MvPolynomial.algebraMap_apply]
    rfl
  | add P R hP hR =>
    simp only [map_add, hP, hR]
    rfl
  | mul_X P v hP =>
    rw [map_mul, map_mul, map_mul, hP, ev_variable]
    refine congrArg _ ((congrFun (WittVector.coeff_mk _ _) _).trans
      ((dite_eq_left_of_eq_true (eq_true v.2)).trans ?_))
    exact ((congrArg (rename fun v : RelationTerm fun _ : ι => m + 1 =>
      (⟨(e v.1.1, v.1.2), v.2⟩ : RelationTerm fun _ : τ => m + 1))
      (MvPolynomial.map_X (algebraMap K Ω) v)).trans
      (rename_X _ v)).symm

private lemma eval_map_const [Fact p.Prime] {K Ω ι σ : Type} [Field K] [Field Ω] [Algebra K Ω]
    (x : WittCoordinateLift p ι Ω) (g : IntegralPolynomialModel.polynomial_coordinate_index K (m + 1) ι) :
    ev K _ (WittCoordinateLift.map (C : Ω →+* Pol_101 Ω fun _ : σ => m + 1) x) g = C (ev K _ x g) :=
  (map_coordinate_eval (IsScalarTower.toAlgHom K Ω (Pol_101 Ω fun _ : σ => m + 1)) x g).symm

private lemma fourier_coeff_translate [Fact p.Prime] {K Ω ι : Type} [Field K] [Field Ω] [Algebra K Ω]
    (x : WittCoordinateLift p ι Ω) (Q : IntegralPolynomialModel.polynomial_coordinate_index K (m + 1) ι) (I : Mat_100 fun _ : ι => m + 1) :
    (shift p m x Q).coeff I = ev K _ x (D p K I Q) := by
  classical
  have hu : ∀ I' : Mat_100 fun _ : ι => m + 1,
      ev K _ (exists_universal_support_polynomial p (fun _ : ι => m + 1) Ω) (monomial I' (1 : K)) = monomial I' 1 := by
    intro I'
    refine (eval_universal_eq_rename (Ω := Ω) id (monomial I' (1 : K))).trans ?_
    rw [MvPolynomial.map_monomial, map_one]
    exact AlgHom.congr_fun rename_id _
  unfold shift
  rw [exists_eval_sub_eq_sum _ _ Q (Finset.Subset.refl _), coeff_sum]
  simp only [eval_map_const, hu, C_mul_monomial, mul_one, coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [derivation_eq_sum_pderiv_1, MvPolynomial.notMem_support_iff.1 h, map_zero]

private lemma universal_support_monomial_eval {K Ω ι κ : Type} [Field K] [Field Ω] [Algebra K Ω]
    (I : Mat_100 fun _ : ι => m + 1) :
    UniformSectionFrameBounds p m (Finsupp.weight (fun v => relation_term_weight_2 p m v.1.2) I)
      (ev K _ (fun l => exists_universal_support_polynomial p (fun _ : ι ⊕ κ => m + 1) Ω (Sum.inl l)) (monomial I (1 : K))) := by
  rw [eval_universal_eq_rename, MvPolynomial.map_monomial, map_one]
  exact section_bounds_rename (p := p) (S := Ω)
    (fun v : RelationTerm fun _ : ι => m + 1 => (⟨(Sum.inl v.1.1, v.1.2), v.2⟩ : RelationTerm fun _ : ι ⊕ κ => m + 1))
    (fun _ => rfl) (monomial_frame_weight_bound (p := p) I (1 : Ω))

private lemma analytic_coordinate_substitution [Fact p.Prime] (galois_double_theta_translate : polynomial_family_hypothesis_2) (polynomial_function_algebra : polynomial_relation_condition_13) {K Ω ι κ : Type}
    [Field K] [CharP K p] [Field Ω] [Algebra K Ω] [Fintype ι] [DecidableEq ι] [Fintype κ]
    (Q : IntegralPolynomialModel.polynomial_coordinate_index K (m + 1) ι) (x : WittCoordinateLift p ι Ω) (J : ι → κ → Ω) (w : ℕ)
    (hA : UniformSectionFrameBounds p m w (shift p m x Q)) (hS : witt_jacobian_condition_1 p m K x J) :
    polynomial_expression_bound_map_of_monomials p m (exists_independent_test_columns J) (weighted_sum_on_count_fibre p m w (shift p m x Q)) =
      polynomial_expression_bound_map_of_monomials p m (exists_independent_test_columns (0 : ι → κ → Ω)) (weighted_sum_on_count_fibre p m w (shift p m x Q)) := by
  classical
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  obtain ⟨x', coefficient_linear_map_3, exists_bounded_automorphy_factor_1⟩ := hS (w + 1)
  let η : WittCoordinateLift p ι (Pol_101 Ω fun _ : ι ⊕ κ => m + 1) :=
    fun l => exists_universal_support_polynomial p (fun _ : ι ⊕ κ => m + 1) Ω (Sum.inl l)
  let φ := (sum_variable_embedding (m := m) (κ := κ) (Ω := Ω) K ι : _ →ₐ[K] _)
  let xs : WittCoordinateLift p ι (Pol_101 Ω fun _ : ι ⊕ κ => m + 1) :=
    WittCoordinateLift.map (φ : (Pol_101 Ω fun _ : κ => m + 1) →+* Pol_101 Ω fun _ : ι ⊕ κ => m + 1) x'
  have hη := jet_compatibility_zero_identity (p := p) (m := m) (κ := κ) (S := Ω) (ι := ι) galois_double_theta_translate
  have h1 : polynomial_jet_compatibility p m x (exists_independent_test_columns J) (xs + η) := by
    have blo_104 : exists_independent_test_columns J = fun l k =>
        Sum.elim (fun _ => 0) (J l) k +
          Sum.elim (fun l' => if l' = l then 1 else 0) (fun _ => 0) k := by
      funext l c
      cases c <;> simp [exists_independent_test_columns]
    rw [blo_104]
    exact polynomial_jet_compatibility_comp galois_double_theta_translate (jet_compatibility_extend_zero K coefficient_linear_map_3) hη
  have h0 : polynomial_jet_compatibility p m x (exists_independent_test_columns 0) (WittCoordinateLift.map C x + η) := by
    have blo_104 : exists_independent_test_columns (0 : ι → κ → Ω) = fun l k =>
        0 + Sum.elim (fun l' => if l' = l then (1 : Ω) else 0) (fun _ => 0) k := by
      funext l c
      cases c <;> simp [exists_independent_test_columns]
    rw [blo_104]
    exact polynomial_jet_compatibility_comp galois_double_theta_translate (witt_coordinate_constant_map (κ := ι ⊕ κ) galois_double_theta_translate x) hη
  rw [← (polynomial_function_algebra p m K Ω ι (ι ⊕ κ) Q x (exists_independent_test_columns J) (xs + η) w hA h1).2,
    ← (polynomial_function_algebra p m K Ω ι (ι ⊕ κ) Q x (exists_independent_test_columns 0) (WittCoordinateLift.map C x + η) w hA h0).2, ← sub_eq_zero]
  have hsub : ∀ a b : Pol_101 Ω fun _ : ι ⊕ κ => m + 1,
      weighted_sum_on_count_fibre p m w a - weighted_sum_on_count_fibre p m w b = weighted_sum_on_count_fibre p m w (a - b) :=
    fun a b => (map_sub (weightedHomogeneousComponent _ w) a b).symm
  rw [hsub]
  refine weighted_fiber_sum_eq_zero ?_
  rw [exists_eval_sub_eq_sum xs η Q (Finset.Subset.refl _), exists_eval_sub_eq_sum (WittCoordinateLift.map C x) η Q (Finset.Subset.refl _),
    ← Finset.sum_sub_distrib]
  refine uniform_section_bounds_sum _ _ fun I _ => ?_
  rw [← sub_mul]
  have hM := universal_support_monomial_eval (p := p) (m := m) (K := K) (Ω := Ω) (κ := κ) I
  have hxs : ∀ g : IntegralPolynomialModel.polynomial_coordinate_index K (m + 1) ι, ev K _ xs g = φ (ev K _ x' g) :=
      fun g => (map_coordinate_eval φ x' g).symm
  rw [hxs, eval_map_const]
  by_cases hI : Finsupp.weight (fun v => relation_term_weight_2 p m v.1.2) I < w
  · have hc : ev K _ x (D p K I Q) = 0 := by
      rw [← fourier_coeff_translate]
      by_contra eva_108
      have := hA I (MvPolynomial.mem_support_iff.2 eva_108)
      omega
    rw [hc, map_zero, sub_zero]
    exact frame_bounds_of_le (section_frame_bounds_mul_1 (section_bounds_rename (include_right_relation_term (σ := ι)) (fun _ => rfl) (exists_bounded_automorphy_factor_1 _ hc)) hM)
      (by omega)
  · have h_loc_21736 : UniformSectionFrameBounds p m 1 (φ (ev K _ x' (D p K I Q)) - C (ev K _ x (D p K I Q))) := by
      refine frame_bound_of_constant_zero ?_
      rw [map_sub, constantCoeff_C]
      change constantCoeff (rename _ _) - _ = 0
      rw [constantCoeff_rename, jet_compatibility_coordinate_transport coefficient_linear_map_3, sub_self]
    exact frame_bounds_of_le (section_frame_bounds_mul_1 h_loc_21736 hM) (by omega)

theorem ring_property : witt_coordinate_ring_condition := by
  intro galois_double_theta_translate polynomial_function_algebra p _ m K Ω ι κ μ _ _ _ _ _ _ _ Q x J w hA hS Ω' _ _ ν b
  classical
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  have : CharP Ω' p := charP_of_injective_algebraMap (algebraMap Ω Ω').injective p
  have hM := analytic_coordinate_substitution galois_double_theta_translate polynomial_function_algebra Q x J w hA hS
  set P := weighted_sum_on_count_fibre p m w (shift p m x Q)
  have key : ∀ A : ι → ι ⊕ κ → Ω,
      polynomial_expression_bound_map_of_monomials p m (fun l a => ∑ c, algebraMap Ω Ω' (A l c) * Sum.elim ν b c a)
              (P.map (algebraMap Ω Ω')) =
        polynomial_expression_bound_map_of_monomials p m (Sum.elim ν b) ((polynomial_expression_bound_map_of_monomials p m A P).map (algebraMap Ω Ω')) := by
    intro A
    rw [map_linear_fraction_generators_1, map_linear_fraction_generators]
  have e1 : (fun l a => ν l a + ∑ k, algebraMap Ω Ω' (J l k) * b k a) =
      fun l a => ∑ c, algebraMap Ω Ω' (exists_independent_test_columns J l c) * Sum.elim ν b c a := by
    funext l a
    simp [exists_independent_test_columns, Fintype.sum_sum_type, apply_ite, ite_mul]
  have e0 : ν = fun l a => ∑ c, algebraMap Ω Ω' (exists_independent_test_columns (0 : ι → κ → Ω) l c) * Sum.elim ν b c a := by
    funext l a
    simp [exists_independent_test_columns, Fintype.sum_sum_type, apply_ite, ite_mul]
  calc polynomial_expression_bound_map_of_monomials p m (fun l a => ν l a + ∑ k, algebraMap Ω Ω' (J l k) * b k a) (P.map (algebraMap Ω Ω'))
      = polynomial_expression_bound_map_of_monomials p m (Sum.elim ν b) ((polynomial_expression_bound_map_of_monomials p m (exists_independent_test_columns J) P).map (algebraMap Ω Ω')) := by rw [e1, key]
    _ = polynomial_expression_bound_map_of_monomials p m (Sum.elim ν b) ((polynomial_expression_bound_map_of_monomials p m (exists_independent_test_columns 0) P).map (algebraMap Ω Ω')) := by rw [hM]
    _ = polynomial_expression_bound_map_of_monomials p m ν (P.map (algebraMap Ω Ω')) := by rw [← key, ← e0]

end ExplicitBounds_1.NumberFieldPolynomials_7.FiltrationBreakpoints
