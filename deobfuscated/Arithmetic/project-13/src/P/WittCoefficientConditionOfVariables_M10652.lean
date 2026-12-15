import P.SmoothDiscriminantChart_M72512
import P.WeightedPolynomialFiltration_M58875

noncomputable section
namespace w_arith.FixedDegree_1
open MvPolynomial Ari_102.Pri_101.PolynomialElimination_2 w_arith.V w_arith.V.CoprimeSumHypotheses w_arith.V.CoprimeSumHypotheses.mv_polynomial_relation_lifting_condition
open w_arith.exists_symplectic_action_with_shift.cartier_image_condition (AnalyticCoordinateData)
open w_arith.exists_symplectic_action_with_shift.Core (MonicPlaneModel)
open w_arith.V.SeparatingFormFamily (witt_evaluation_submodule bounded_adjoin_representation)

namespace PolynomialSubstitution_10

def adjoint_span_bound_1 (p : ℕ) {ζ : Type} {dep : ζ → ℕ} (a : Mat_100 dep) : ℕ :=
  Finsupp.weight (fun v : RelationTerm dep => p ^ v.1.2) a

def graded_atlas_locus (p : ℕ) {ζ : Type} (dep : ζ → ℕ) (K : Type) [CommRing K] (γ : ℤ) :
    Set (Pol_101 K dep) :=
  {x | ∀ a ∈ x.support, (adjoint_span_bound_1 p a : ℤ) ≤ γ}

lemma graded_atlas_mul {p : ℕ} {ζ : Type} {dep : ζ → ℕ} {K : Type} [CommRing K] {γ δ : ℤ}
    {x y : Pol_101 K dep} (hx : x ∈ graded_atlas_locus p dep K γ) (hy : y ∈ graded_atlas_locus p dep K δ) :
    x * y ∈ graded_atlas_locus p dep K (γ + δ) := by
  classical
  intro a ha
  obtain ⟨a₁, h₁, a₂, h₂, rfl⟩ := Finset.mem_add.mp (support_mul x y ha)
  have e₁ := hx a₁ h₁
  have e₂ := hy a₂ h₂
  unfold adjoint_span_bound_1 at e₁ e₂ ⊢
  rw [map_add, Nat.cast_add]
  omega

lemma mem_filtration_of_le_2 {p : ℕ} {ζ : Type} {dep : ζ → ℕ} {K : Type} [CommRing K] {γ δ : ℤ}
    {x : Pol_101 K dep} (hx : x ∈ graded_atlas_locus p dep K γ) (h : γ ≤ δ) : x ∈ graded_atlas_locus p dep K δ :=
  fun a ha => (hx a ha).trans h

lemma variable_mem_graded_locus {p : ℕ} {ζ : Type} {dep : ζ → ℕ} {K : Type} [Field K] (v : RelationTerm dep) :
    X v ∈ graded_atlas_locus p dep K (p ^ v.1.2 : ℕ) := by
  intro a ha
  rw [support_X, Finset.mem_singleton] at ha
  subst ha
  simp [adjoint_span_bound_1, Finsupp.weight_apply, Finsupp.sum_single_index]

def witt_coefficient_filtration (p m : ℕ) (ζ μ K : Type) [Field K] :
    MultivariatePolynomial_2.Mri_100 (Pol_101 (Pol_101 K fun _ : ζ => m + 1) fun _ : μ => m + 1) where
  F γ :=
    { carrier := {P | ∀ b, P.coeff b ∈ graded_atlas_locus p (fun _ : ζ => m + 1) K (γ + adjoint_span_bound_1 p b)}
      add_mem' := fun {P Q} hP hQ b a ha => by
        classical
        rw [show (P + Q).coeff b = P.coeff b + Q.coeff b by simp] at ha
        rcases Finset.mem_union.mp (support_add ha) with h | h
        · exact hP b a h
        · exact hQ b a h
      zero_mem' := fun b a ha => by simp at ha
      neg_mem' := fun {P} hP b a ha => by
        rw [coeff_neg, support_neg] at ha
        exact hP b a ha }
  one := fun b a ha => by
    classical
    rw [coeff_one] at ha
    split_ifs at ha with h
    · subst h
      rw [support_one, Finset.mem_singleton] at ha
      subst ha
      simp [adjoint_span_bound_1]
    · simp at ha
  mul := fun {x y P Q} hP hQ b a ha => by
    classical
    rw [coeff_mul] at ha
    obtain ⟨⟨b₁, b₂⟩, hb, ha'⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum ha)
    have h := graded_atlas_mul (hP b₁) (hQ b₂) a ha'
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hb
    have : adjoint_span_bound_1 p b = adjoint_span_bound_1 p b₁ + adjoint_span_bound_1 p b₂ := by rw [← hb]; unfold adjoint_span_bound_1; rw [map_add]
    rw [this, Nat.cast_add]
    linarith

lemma polynomial_filtration_monotone_2 (p m : ℕ) (ζ μ K : Type) [Field K] : Monotone (witt_coefficient_filtration p m ζ μ K).F :=
  fun _ _ h _ hP b => mem_filtration_of_le_2 (hP b) (by linarith)

lemma constant_mem_witt_coefficient_filtration {p m : ℕ} {ζ μ K : Type} [Field K] {γ : ℤ}
    {c : Pol_101 K fun _ : ζ => m + 1} (hc : c ∈ graded_atlas_locus p _ K γ) :
    (C c : Pol_101 _ fun _ : μ => m + 1) ∈ (witt_coefficient_filtration p m ζ μ K).F γ := by
  classical
  intro b a ha
  rw [coeff_C] at ha
  split_ifs at ha with h
  · subst h
    simpa [adjoint_span_bound_1] using hc a ha
  · simp at ha

lemma variable_mem_witt_filtration {p m : ℕ} {ζ μ K : Type} [Field K] (v : RelationTerm fun _ : μ => m + 1) :
    (X v : Pol_101 (Pol_101 K fun _ : ζ => m + 1) fun _ : μ => m + 1) ∈
      (witt_coefficient_filtration p m ζ μ K).F (-(p ^ v.1.2 : ℕ) : ℤ) := by
  classical
  intro b a ha
  rw [coeff_X] at ha
  split_ifs at ha with h
  · subst h
    rw [support_one, Finset.mem_singleton] at ha
    subst ha
    simp [adjoint_span_bound_1, Finsupp.weight_apply, Finsupp.sum_single_index]
  · simp at ha

lemma witt_coefficient_condition_of_variables {p : ℕ} {m : ℕ} {ζ μ K : Type} [Field K] (k : μ) :
    MultivariatePolynomial_2.witt_coefficient_condition (witt_coefficient_filtration p m ζ μ K) (-1) m (exists_universal_support_polynomial p (fun _ : μ => m + 1) (Pol_101 K fun _ : ζ => m + 1) k) := by
  intro j hj
  simp only [exists_universal_support_polynomial, WittVector.coeff_mk, dite_eq_left (Nat.lt_succ_of_le hj)]
  have := variable_mem_witt_filtration (p := p) (ζ := ζ) (K := K)
    (⟨(k, j), Nat.lt_succ_of_le hj⟩ : RelationTerm fun _ : μ => m + 1)
  simpa using this

lemma filtration_pow_mem {S : Type} [CommRing S] (Φ : MultivariatePolynomial_2.Mri_100 S) {x : S} (hx : x ∈ Φ.F 0) (n : ℕ) :
    x ^ n ∈ Φ.F 0 := by
  induction n with
  | zero => simpa using Φ.one
  | succ n ih => rw [pow_succ]; simpa using Φ.mul ih hx

lemma prod_mem_filtration_sum_1 {S α : Type} [CommRing S] (Φ : MultivariatePolynomial_2.Mri_100 S) (s : Finset α) (f : α → S)
    (h : ∀ i ∈ s, f i ∈ Φ.F 0) : ∏ i ∈ s, f i ∈ Φ.F 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Φ.one
  | insert i s hi ih =>
    rw [Finset.prod_insert hi]
    simpa using Φ.mul (h i (Finset.mem_insert_self _ _))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

lemma universal_support_coeff_mem {p m : ℕ} {ζ K : Type} [Field K] (v : ζ) (j : ℕ) (hj : j ≤ m) :
    (exists_universal_support_polynomial p (fun _ : ζ => m + 1) K v).coeff j ∈ graded_atlas_locus p (fun _ : ζ => m + 1) K (p ^ j : ℕ) := by
  have h := variable_mem_graded_locus (p := p) (K := K) (dep := fun _ : ζ => m + 1)
    ⟨(v, j), Nat.lt_succ_of_le hj⟩
  simp only [exists_universal_support_polynomial, WittVector.coeff_mk, dite_eq_left (Nat.lt_succ_of_le hj)]
  exact h

lemma scaled_weight_eq_weights {p m : ℕ} [Fact p.Prime] {ζ : Type} (a : Mat_100 fun _ : ζ => m + 1) :
    finrank_adjoin_le_card_of_galois_labels p 1 a * (p : ℝ) ^ m = adjoint_span_bound_1 p a := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [finrank_adjoin_le_card_of_galois_labels, adjoint_span_bound_1, Finsupp.weight_apply, Finsupp.sum, Finset.sum_mul, Nat.cast_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [exists_monic_division_degree_bound, Pi.one_apply, one_mul, smul_eq_mul, nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow]
  field_simp
  ring

lemma weight_eq_adjoint_span_bound {p : ℕ} {ζ : Type} {dep : ζ → ℕ} (a : Mat_100 dep) :
    Finsupp.weight (fun v : RelationTerm dep => ((p ^ v.1.2 : ℕ) : ℤ)) a = (adjoint_span_bound_1 p a : ℤ) := by
  simp only [adjoint_span_bound_1, Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, nsmul_eq_mul, smul_eq_mul,
    Nat.cast_mul]

def coordinate_relation_term (m : ℕ) {μ : Type} (o : μ) : RelationTerm fun _ : μ => m + 1 := ⟨(o, 0), Nat.succ_pos m⟩

def coordinate_polynomial_atlas_hypotheses (m : ℕ) {μ S : Type} [CommRing S] (o : μ) : Pol_101 S fun _ : μ => m + 1 :=
  X (coordinate_relation_term m o)

lemma universal_polynomial_coeff_zero {p m : ℕ} {μ S : Type} [CommRing S] (o : μ) :
    (exists_universal_support_polynomial p (fun _ : μ => m + 1) S o).coeff 0 = coordinate_polynomial_atlas_hypotheses m o := by
  simp [exists_universal_support_polynomial, WittVector.coeff_mk, coordinate_polynomial_atlas_hypotheses, coordinate_relation_term]

def constant_weight_atlas (m b : ℕ) {μ S : Type} [CommRing S] (t : S) (o : μ) :
    Pol_101 S fun _ : μ => m + 1 :=
  C t * ∑ i ∈ Finset.range (b + 1), (-coordinate_polynomial_atlas_hypotheses m o) ^ i

def auxiliary_witt_family (p : ℕ) [Fact p.Prime] (m b δ : ℕ) {ι S : Type} [CommRing S]
    (u : WittVector p S) (u' : ι → WittVector p S) (t : ι → S) :
    WittCoordinateLift p (Option ι ⊕ ι) (Pol_101 S fun _ : Option ι => m + 1) :=
  Sum.elim (fun o => o.elim
      (WittVector.map C u + (δ : WittVector p _) * exists_universal_support_polynomial p (fun _ : Option ι => m + 1) S none)
      fun l => WittVector.map C (u' l) * (1 + exists_universal_support_polynomial p (fun _ : Option ι => m + 1) S (some l)))
    fun l => WittVector.teichmuller p (constant_weight_atlas m b (t l) (some l))

lemma witt_cast_eq_teichmuller_of_binary {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] {δ : ℕ}
    (hδ : δ = 0 ∨ δ = 1) : ((δ : ℕ) : WittVector p A) = WittVector.teichmuller p (δ : A) := by
  rcases hδ with rfl | rfl
  · simp
  · simp

lemma map_auxiliary_witt_family (p : ℕ) [Fact p.Prime] (m b δ : ℕ) {ι S S' : Type} [CommRing S]
    [CommRing S'] (f : S →+* S') (u : WittVector p S) (u' : ι → WittVector p S) (t : ι → S) :
    WittCoordinateLift.map (MvPolynomial.map f) (auxiliary_witt_family p m b δ u u' t) =
      auxiliary_witt_family p m b δ (WittVector.map f u) (fun l => WittVector.map f (u' l)) (f ∘ t) := by
  have hC : ∀ a : WittVector p S, WittVector.map (MvPolynomial.map f)
      (WittVector.map (C : S →+* Pol_101 S fun _ : Option ι => m + 1) a) =
        WittVector.map C (WittVector.map f a) := fun a => by
    ext j; simp [WittVector.map_coeff]
  funext z
  rcases z with (_ | l) | l
  · simp only [WittCoordinateLift.map, auxiliary_witt_family, Sum.elim_inl, Option.elim, map_add, map_mul, map_natCast, hC,
      map_universal_witt_polynomial_1]
  · simp only [WittCoordinateLift.map, auxiliary_witt_family, Sum.elim_inl, Option.elim, map_add, map_mul, map_one, hC,
      map_universal_witt_polynomial_1]
  · simp only [WittCoordinateLift.map, auxiliary_witt_family, Sum.elim_inr, WittVector.map_teichmuller, constant_weight_atlas,
      coordinate_polynomial_atlas_hypotheses, map_mul, map_C, map_sum, map_pow, map_neg, Function.comp_apply]
    congr 2
    refine Finset.sum_congr rfl fun i _ => ?_
    erw [MvPolynomial.map_X]

lemma auxiliary_witt_of_monic_plane_model {p : ℕ} [Fact p.Prime] {K : Type} [CommRing K] (m b δ : ℕ)
    {ι S : Type} [CommRing S] [Algebra K S] {u v : WittVector p S} {u' v' : ι → WittVector p S}
    (hu : MonicPlaneModel (m + 1) u v) (hu' : ∀ l, MonicPlaneModel (m + 1) (u' l) (v' l)) (t : ι → S)
    (R : Pol_101 K fun _ : Option ι ⊕ ι => m + 1) :
    ev K _ (auxiliary_witt_family p m b δ u u' t) R = ev K _ (auxiliary_witt_family p m b δ v v' t) R := by
  have hC : ∀ {a a' : WittVector p S}, MonicPlaneModel (m + 1) a a' →
      WittVector.truncate (m + 1) (WittVector.map (C : S →+* Pol_101 S fun _ : Option ι => m + 1) a) =
        WittVector.truncate (m + 1) (WittVector.map C a') := fun {a a'} h => by
    rw [← dvd_cleared_substitution]
    intro j hj
    simp [WittVector.map_coeff, h j hj]
  apply mv_polynomial_relation_lifting_condition.ev_eq_of_truncate_eq
  rintro ((_ | l) | l)
  · rw [dvd_cleared_substitution]
    simp only [auxiliary_witt_family, Sum.elim_inl, Option.elim, map_add, map_mul, hC hu]
  · rw [dvd_cleared_substitution]
    simp only [auxiliary_witt_family, Sum.elim_inl, Option.elim, map_add, map_mul, hC (hu' l)]
  · exact fun _ _ => rfl

lemma constant_mem_graded_atlas {p : ℕ} {ζ : Type} {dep : ζ → ℕ} {K : Type} [Field K] (c : K) {γ : ℤ}
    (hγ : 0 ≤ γ) : (C c : Pol_101 K dep) ∈ graded_atlas_locus p dep K γ := by
  classical
  intro a ha
  rw [mem_support_iff, coeff_C] at ha
  split_ifs at ha with h
  · subst h; simpa [adjoint_span_bound_1] using hγ
  · exact absurd rfl ha

lemma witt_coeff_filtration_bound {p : ℕ} [Fact p.Prime] {m : ℕ} {ζ μ K : Type} [Field K]
    (a : WittVector p (Pol_101 K fun _ : ζ => m + 1)) (γ : ℕ)
    (ha : ∀ j ≤ m, a.coeff j ∈ graded_atlas_locus p (fun _ : ζ => m + 1) K (γ * p ^ j : ℕ)) :
    MultivariatePolynomial_2.witt_coefficient_condition (witt_coefficient_filtration p m ζ μ K) γ m (WittVector.map C a) := by
  intro j hj
  rw [WittVector.map_coeff]
  have := constant_mem_witt_coefficient_filtration (μ := μ) (ha j hj)
  simpa using this

lemma witt_constant_mem_filtration_zero {p m : ℕ} {ζ μ K : Type} [Field K] (o : μ) :
    (coordinate_polynomial_atlas_hypotheses m o : Pol_101 (Pol_101 K fun _ : ζ => m + 1) fun _ : μ => m + 1) ∈ (witt_coefficient_filtration p m ζ μ K).F 0 :=
  polynomial_filtration_monotone_2 p m ζ μ K (by norm_num) (variable_mem_witt_filtration (p := p) (ζ := ζ) (K := K)
    (⟨(o, 0), Nat.succ_pos m⟩ : RelationTerm fun _ : μ => m + 1))

def witt_atlas_of_coordinates (p : ℕ) [Fact p.Prime] (m b δ D : ℕ) {K ι S : Type} [Field K] [CommRing S]
    [Algebra K S] [Fintype ι] (R : Pol_101 K fun _ : Option ι ⊕ ι => m + 1) (u : WittVector p S)
    (u' : ι → WittVector p S) (t : ι → S) : Pol_101 S fun _ : Option ι => m + 1 :=
  (∏ l, (1 + coordinate_polynomial_atlas_hypotheses m (some l)) ^ (D * p ^ m)) * ev K _ (auxiliary_witt_family p m b δ u u' t) R

def universal_witt_coordinate_lift_1 (p : ℕ) (m : ℕ) (K ι κ : Type) [CommRing K] :
    WittCoordinateLift p ((Option ι ⊕ ι) ⊕ Option ι × κ) (Pol_101 K fun _ : (Option ι ⊕ ι) ⊕ Option ι × κ => m + 1) :=
  exists_universal_support_polynomial p _ K

lemma weight_filtration_adjoint_bound {p : ℕ} [Fact p.Prime] {m : ℕ} {K ι κ : Type} [Field K]
    [Fintype ι] (b δ D k θ : ℕ) (hδ : δ = 0 ∨ δ = 1)
    (R : Pol_101 K fun _ : Option ι ⊕ ι => m + 1)
    (hR : R ∈ weight_filtration_1 p (fun _ : Option ι ⊕ ι => m + 1) K 1 k) (J : Mat_100 fun _ : Option ι => m + 1)
    (blo_104 : adjoint_span_bound_1 p J < (θ + 1) * p ^ m) :
    (witt_atlas_of_coordinates p m b δ D R (universal_witt_coordinate_lift_1 p m K ι κ (.inl (.inl none)))
      (fun l => universal_witt_coordinate_lift_1 p m K ι κ (.inl (.inl (some l))))
      (fun l => (universal_witt_coordinate_lift_1 p m K ι κ (.inl (.inr l))).coeff 0)).coeff J ∈
      weight_filtration_1 p (fun _ : (Option ι ⊕ ι) ⊕ Option ι × κ => m + 1) K 1 (k + θ + 1 : ℕ) := by
  set ζ := (Option ι ⊕ ι) ⊕ Option ι × κ
  set univ := universal_witt_coordinate_lift_1 p m K ι κ with huniv
  have hΦ := polynomial_filtration_monotone_2 p m ζ (Option ι) K
  set Φ := witt_coefficient_filtration p m ζ (Option ι) K with h_arg_2180
  have hu1 : ∀ v : ζ, MultivariatePolynomial_2.witt_coefficient_condition Φ 1 m (WittVector.map C (univ v)) := fun v =>
    witt_coeff_filtration_bound _ 1 fun j hj => by
      have := universal_support_coeff_mem (p := p) (K := K) v j hj
      simp only [one_mul]
      exact this
  have hu2 : ∀ v : ζ, MultivariatePolynomial_2.witt_coefficient_condition Φ 2 m (WittVector.map C (univ v)) := fun v =>
    witt_coeff_filtration_bound _ 2 fun j hj => mem_filtration_of_le_2 (p := p) (x := (univ v).coeff j)
      (universal_support_coeff_mem (p := p) (K := K) v j hj) (by
      push_cast
      have : (0 : ℤ) ≤ (p : ℤ) ^ j := by positivity
      linarith)
  have hargs : ∀ z, MultivariatePolynomial_2.witt_coefficient_condition Φ 1 m (auxiliary_witt_family p m b δ (univ (.inl (.inl none)))
      (fun l => univ (.inl (.inl (some l)))) (fun l => (univ (.inl (.inr l))).coeff 0) z) := by
    rintro ((_ | l) | l)
    · simp only [auxiliary_witt_family, Sum.elim_inl, Option.elim]
      refine (hu1 _).add ?_
      rw [witt_cast_eq_teichmuller_of_binary hδ, ← map_natCast (C : Pol_101 K (fun _ : ζ => m + 1) →+* _)]
      have hc : ((δ : Pol_101 K fun _ : ζ => m + 1)) ∈ graded_atlas_locus p (fun _ : ζ => m + 1) K 2 := by
        rw [← map_natCast (C : K →+* Pol_101 K fun _ : ζ => m + 1)]
        exact constant_mem_graded_atlas _ (by norm_num)
      have h := (MultivariatePolynomial_2.witt_coefficient_condition.witt_weight_bound_teichmuller (m := m) (p := p) (constant_mem_witt_coefficient_filtration (μ := Option ι) hc)).mul
        (witt_coefficient_condition_of_variables (p := p) (ζ := ζ) (K := K) (none : Option ι))
      norm_num at h
      exact h
    · simp only [auxiliary_witt_family, Sum.elim_inl, Option.elim, mul_add, mul_one]
      have h := (hu2 (.inl (.inl (some l)))).mul
        (witt_coefficient_condition_of_variables (p := p) (ζ := ζ) (K := K) (some l : Option ι))
      norm_num at h
      exact (hu1 _).add h
    · simp only [auxiliary_witt_family, Sum.elim_inr]
      refine MultivariatePolynomial_2.witt_coefficient_condition.witt_weight_bound_teichmuller ?_
      have exc_101 : (univ (.inl (.inr l))).coeff 0 ∈ graded_atlas_locus p (fun _ : ζ => m + 1) K 1 := by
        have := universal_support_coeff_mem (p := p) (K := K) (m := m) (Sum.inl (Sum.inr l) : ζ) 0
          (Nat.zero_le m)
        simp only [pow_zero, Nat.cast_one] at this
        exact this
      have ht : C ((univ (.inl (.inr l))).coeff 0) ∈ Φ.F 1 := constant_mem_witt_coefficient_filtration exc_101
      have hs : ∑ i ∈ Finset.range (b + 1), (-coordinate_polynomial_atlas_hypotheses m (some l)) ^ i ∈ Φ.F 0 :=
        AddSubgroup.sum_mem _ fun i _ => filtration_pow_mem _ (AddSubgroup.neg_mem _ (witt_constant_mem_filtration_zero _)) i
      simpa [constant_weight_atlas] using Φ.mul ht hs
  have hG : ev K _ (auxiliary_witt_family p m b δ (univ (.inl (.inl none)))
      (fun l => univ (.inl (.inl (some l)))) (fun l => (univ (.inl (.inr l))).coeff 0)) R ∈
        Φ.F ((k * p ^ m : ℕ) : ℤ) := by
    refine MultivariatePolynomial_2.Mri_100.aeval_mem_complexity_filtration Φ hΦ ?_ (fun v => ((p ^ v.1.2 : ℕ) : ℤ)) _ _ R ?_ ?_
    · intro c
      classical
      rw [MvPolynomial.algebraMap_apply]
      refine constant_mem_witt_coefficient_filtration (γ := 0) ?_
      intro a ha
      rw [MvPolynomial.algebraMap_apply, mem_support_iff, coeff_C] at ha
      split_ifs at ha with h
      · subst h; simp [adjoint_span_bound_1]
      · exact absurd rfl ha
    · intro v _
      have := hargs v.1.1 v.1.2 (Nat.le_of_lt_succ v.2)
      simpa using this
    · intro a ha
      rw [weight_eq_adjoint_span_bound]
      have h1 := hR ha
      simp only [Set.mem_ofPred_eq] at h1
      have h2 := scaled_weight_eq_weights (p := p) a
      have projection_intertwines_matrix : (0 : ℝ) < (p : ℝ) ^ m := by
        have := (Fact.out : p.Prime).pos; positivity
      have : (adjoint_span_bound_1 p a : ℝ) ≤ k * (p : ℝ) ^ m := by
        rw [← h2]; exact mul_le_mul_of_nonneg_right h1 projection_intertwines_matrix.le
      exact_mod_cast this
  have hP0 : ∏ l, (1 + coordinate_polynomial_atlas_hypotheses m (some l)) ^ (D * p ^ m) ∈ Φ.F 0 :=
    prod_mem_filtration_sum_1 _ _ _ fun l _ => filtration_pow_mem _ ((Φ.F 0).add_mem (by simpa using Φ.one)
      (witt_constant_mem_filtration_zero _)) _
  have hP := Φ.mul hP0 hG
  rw [zero_add] at hP
  rw [weight_filtration_1, mem_restrictSupport_iff]
  intro a ha
  have h1 := hP J a ha
  have h2 := scaled_weight_eq_weights (p := p) a
  have projection_intertwines_matrix : (0 : ℝ) < (p : ℝ) ^ m := by
    have := (Fact.out : p.Prime).pos; positivity
  change finrank_adjoin_le_card_of_galois_labels p 1 a ≤ ((k + θ + 1 : ℕ) : ℝ)
  have h_loc_21736 : (adjoint_span_bound_1 p a : ℝ) ≤ k * (p : ℝ) ^ m + adjoint_span_bound_1 p J := by exact_mod_cast h1
  have hJ' : (adjoint_span_bound_1 p J : ℝ) ≤ (θ + 1) * (p : ℝ) ^ m := by exact_mod_cast blo_104.le
  have : finrank_adjoin_le_card_of_galois_labels p 1 a * (p : ℝ) ^ m ≤ ((k + θ + 1 : ℕ) : ℝ) * (p : ℝ) ^ m := by
    push_cast; nlinarith
  exact le_of_mul_le_mul_right this projection_intertwines_matrix

lemma adjoint_span_bound_le_index {p : ℕ} {m Γ : ℕ} {μ : Type} (hΓ : 2 * m + 2 ≤ Γ)
    (J : Mat_100 fun _ : μ => m + 1) : adjoint_span_bound_1 p J ≤ index p m Γ J := by
  unfold adjoint_span_bound_1 index
  simp only [Finsupp.weight_apply, Finsupp.sum]
  refine Finset.sum_le_sum fun v _ => ?_
  simp only [smul_eq_mul]
  have wed_100 := v.2
  refine Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ ?_)
  simp at wed_100; omega

lemma index_add_single_none {p : ℕ} {m Γ : ℕ} {ι : Type} (J : Mat_100 fun _ : Option ι => m + 1)
    (n : ℕ) : index p m Γ (J + Finsupp.single (coordinate_relation_term m none) n) = index p m Γ J + n * Γ := by
  unfold index
  rw [map_add]
  erw [Finsupp.weight_single]
  simp [coordinate_relation_term, mul_comm]

lemma pow_mem_witt_evaluation (special_linear : SeparatingFormFamily.polynomial_elimination_condition_70) {p : ℕ} [Fact p.Prime] {K S η : Type} [Field K]
    [CharP K p] [CommRing S] [Algebra K S] (n : ℕ) (w : η → WittVector p S) {a : S} {d : ℝ}
    (ha : a ∈ witt_evaluation_submodule p K n w d) (e : ℕ) : a ^ e ∈ witt_evaluation_submodule p K n w (e * d) := by
  obtain ⟨_, h1, hmul, -⟩ := special_linear p K n η S w
  induction e with
  | zero => simpa using h1
  | succ e ih =>
    rw [pow_succ]
    have := hmul _ _ _ _ ih ha
    convert this using 2
    push_cast; ring

lemma int_cast_mem_witt_evaluation (special_linear : SeparatingFormFamily.polynomial_elimination_condition_70) {p : ℕ} [Fact p.Prime] {K S η : Type}
    [Field K] [CharP K p] [CommRing S] [Algebra K S] (m : ℕ) (w : η → WittVector p S) (z : ℤ) :
    (z : S) ∈ witt_evaluation_submodule p K (m + 1) w 0 := by
  obtain ⟨-, -, -, -, hint, -⟩ := special_linear p K (m + 1) η S w
  have := hint z 0 (Nat.succ_pos m)
  rw [← WittVector.constantCoeff_apply, map_intCast] at this
  simpa using this

lemma constant_coefficient_power (special_linear : SeparatingFormFamily.polynomial_elimination_condition_70) {p : ℕ} [Fact p.Prime] {K S η : Type}
    [Field K] [CharP K p] [CommRing S] [Algebra K S] (m c : ℕ) (w : η → WittVector p S)
    {a : WittVector p S} (ha : bounded_adjoin_representation p K (m + 1) w c a) :
    a.coeff 0 ^ p ^ m ∈ witt_evaluation_submodule p K (m + 1) w c := by
  have h := pow_mem_witt_evaluation special_linear (m + 1) w (ha 0 (Nat.succ_pos m)) (p ^ m)
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  convert h using 2
  push_cast
  field_simp
  ring

end PolynomialSubstitution_10

end w_arith.FixedDegree_1
