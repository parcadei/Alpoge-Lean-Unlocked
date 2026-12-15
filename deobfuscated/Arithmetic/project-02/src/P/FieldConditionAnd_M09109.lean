import P.AffineRatioCoverBounds_M31453

namespace w_arith.UniformTestBounds.PolynomialGenerators_1
open has_bounded_polynomial_representation.V Polynomial
open scoped Classical Polynomial.Bivariate
variable {K L : Type} [Field K] [Field L] [Algebra K L] {P P' : Subring K → Prop}

theorem subring_condition_const (p : Prop) : subring_valuation_condition fun _ : Subring K => p := fun _ h => ⟨∅, by simp, fun _ _ => h⟩

theorem exists_finite_subfield_witness (a : K) : subring_valuation_condition fun R : Subring K => a ∈ R :=
  fun _ h => ⟨{a}, by simpa, fun _ h => by simpa using h⟩

theorem subring_valuation_condition_congr (h : subring_valuation_condition P) (e : ∀ R, P' R ↔ P R) : subring_valuation_condition P' := by
  rwa [show P' = P from funext fun R => propext (e R)]

theorem field_condition_and (h : subring_valuation_condition P) (h' : subring_valuation_condition P') : subring_valuation_condition fun R => P R ∧ P' R := fun R ⟨a, a'⟩ => by
  obtain ⟨s, hs, f⟩ := h R a
  obtain ⟨s', hs', f'⟩ := h' R a'
  refine ⟨s ∪ s', by simp [hs, hs'], fun R' e => ?_⟩
  rw [Finset.coe_union, Set.union_subset_iff] at e
  exact ⟨f _ e.1, f' _ e.2⟩

theorem subring_condition_exists {ι : Sort*} {P : ι → Subring K → Prop} (h : ∀ i, subring_valuation_condition (P i)) : subring_valuation_condition fun R => ∃ i, P i R :=
  fun R ⟨i, a⟩ => by
    obtain ⟨s, hs, f⟩ := h i R a
    exact ⟨s, hs, fun R' e => ⟨i, f _ e⟩⟩

theorem subring_condition_imp {p : Prop} (h : p → subring_valuation_condition P) : subring_valuation_condition fun R => p → P R := by
  by_cases e : p
  · exact subring_valuation_condition_congr (h e) (by simp [e])
  · exact subring_valuation_condition_congr (subring_condition_const True) (by simp [e])

theorem subring_condition_finset_forall {ι : Type} (T : Finset ι) {P : ι → Subring K → Prop} (h : ∀ i, subring_valuation_condition (P i)) :
    subring_valuation_condition fun R => ∀ i ∈ T, P i R := by
  induction T using Finset.induction_on with
  | empty => exact subring_valuation_condition_congr (subring_condition_const True) (by simp)
  | insert i T _ ih => exact subring_valuation_condition_congr (field_condition_and (h i) ih) (by simp)

theorem subring_valuation_condition_forall {ι : Type} (T : Finset ι) {P : ι → Subring K → Prop} (h : ∀ i, subring_valuation_condition (P i))
    (h' : ∀ i ∉ T, ∀ R, P i R) : subring_valuation_condition fun R => ∀ i, P i R :=
  subring_valuation_condition_congr (subring_condition_finset_forall T h) fun R => ⟨fun a i _ => a i, fun a i => if e : i ∈ T then a i e else h' i e R⟩

theorem subring_valuation_forall {ι : Type} [Fintype ι] {P : ι → Subring K → Prop} (h : ∀ i, subring_valuation_condition (P i)) :
    subring_valuation_condition fun R => ∀ i, P i R := subring_valuation_condition_forall Finset.univ h (by simp)

theorem exists_finite_vanishing_test_1 (s : Set L) (y : L) : subring_valuation_condition fun R : Subring K => y ∈ gen R s := fun R h => by
  have two : ∀ {x y z : L}, (∀ C : Subring L, x ∈ C → y ∈ C → z ∈ C) →
      (∃ t : Finset K, ↑t ⊆ (R : Set K) ∧ ∀ R' : Subring K, ↑t ⊆ (R' : Set K) → x ∈ gen R' s) →
      (∃ t : Finset K, ↑t ⊆ (R : Set K) ∧ ∀ R' : Subring K, ↑t ⊆ (R' : Set K) → y ∈ gen R' s) →
      ∃ t : Finset K, ↑t ⊆ (R : Set K) ∧ ∀ R' : Subring K, ↑t ⊆ (R' : Set K) → z ∈ gen R' s := by
    rintro x y z H ⟨t, ht, f⟩ ⟨t', ht', f'⟩
    refine ⟨t ∪ t', by simp [ht, ht'], fun R' e => ?_⟩
    rw [Finset.coe_union, Set.union_subset_iff] at e
    exact H _ (f _ e.1) (f' _ e.2)
  induction h using Subring.closure_induction with
  | mem x hx =>
    rcases hx with ⟨a, ha, rfl⟩ | hx
    · exact ⟨{a}, by simpa, fun _ e => algebra_map_mem_gen_1 (by simpa using e)⟩
    · exact ⟨∅, by simp, fun _ _ => coordinate_mem_generated_field hx⟩
  | zero => exact ⟨∅, by simp, fun _ _ => zero_mem _⟩
  | one => exact ⟨∅, by simp, fun _ _ => one_mem _⟩
  | add x y _ _ hx hy => exact two (fun _ => add_mem) hx hy
  | neg x _ hx => exact two (fun _ a _ => neg_mem a) hx hx
  | mul x y _ _ hx hy => exact two (fun _ => mul_mem) hx hy

theorem is_integral_iff_polynomial_expansion (C : Subring L) (x : L) :
    IsIntegral C x ↔ ∃ p : L[X], (p.Monic ∧ p.eval x = 0) ∧ ∀ i, p.coeff i ∈ C := by
  constructor
  · rintro ⟨p, hp, e⟩
    exact ⟨p.map (algebraMap C L), ⟨hp.map _, by rwa [eval_map]⟩, fun i => by rw [coeff_map]; exact (p.coeff i).2⟩
  · rintro ⟨p, ⟨hp, e⟩, hc⟩
    have : p ∈ lifts (algebraMap C L) := (lifts_iff_coeff_lifts p).2 fun i => ⟨⟨_, hc i⟩, rfl⟩
    obtain ⟨q, rfl, -, hq⟩ := lifts_and_natDegree_eq_and_monic this hp
    exact ⟨q, hq, by rwa [eval_map] at e⟩

theorem approximation_subring_condition (φ y : L) : subring_valuation_condition fun R : Subring K => y ∈ preserves_product_and_polynomial_of_approx R φ :=
  subring_valuation_condition_congr (subring_condition_exists fun p : L[X] => field_condition_and (subring_condition_const _) (subring_valuation_condition_forall p.support (fun i => exists_finite_vanishing_test_1 {φ} (p.coeff i))
    fun i hi R => by rw [notMem_support_iff.1 hi]; exact zero_mem _)) fun _ => mem_integral_closure_adjoin_iff.trans (is_integral_iff_polynomial_expansion _ _)

theorem subring_condition_generated_mem (s : Set L) (y : L) : subring_valuation_condition fun R : Subring K => subring_element_condition (gen R s) y :=
  field_condition_and (subring_condition_const _) (field_condition_and (exists_finite_vanishing_test_1 _ _) (exists_finite_vanishing_test_1 _ _))

theorem subring_element_principle (y : K) : subring_valuation_condition fun R : Subring K => subring_element_condition R y :=
  field_condition_and (subring_condition_const _) (field_condition_and (exists_finite_subfield_witness _) (exists_finite_subfield_witness _))

theorem finite_range_coeff_1 (p : K[X][Y]) : subring_valuation_condition fun R : Subring K => ∀ i j, (p.coeff i).coeff j ∈ R :=
  subring_valuation_condition_forall p.support (fun i => subring_valuation_condition_forall (p.coeff i).support (fun _ => exists_finite_subfield_witness _)
    fun j hj R => by rw [notMem_support_iff.1 hj]; exact zero_mem _)
    fun i hi R j => by rw [notMem_support_iff.1 hi]; exact zero_mem _

theorem exists_spanning_family_in_set {n : ℕ} (e : Fin n → L) (y : L) : subring_valuation_condition fun R : Subring K => bounded_adjoin_representation R e y :=
  subring_condition_exists fun _ => field_condition_and (subring_valuation_forall fun _ => exists_finite_subfield_witness _) (subring_condition_const _)

theorem projective_specialization_bound (h : subring_valuation_condition P) (a : ∀ R, P' R → P R) (b : ∀ R R', P' R → P R' → P' R') : subring_valuation_condition P' := fun R e => by
  obtain ⟨s, hs, f⟩ := h R (a R e)
  exact ⟨s, hs, fun R' e' => b R R' e (f _ e')⟩

variable {m : ℕ} (Q : Fin m → PadicComplexValuation K L)

theorem prime_power_window_subring_condition (c : AnalyticLocalSection K L m) : subring_valuation_condition fun R : Subring K => c.Num_100 R Q := by
  have h1 : subring_valuation_condition fun R : Subring K => ∀ i j, (c.G.coeff i).coeff j ∈ R ∧ (c.h.coeff i).coeff j ∈ R :=
    subring_valuation_condition_congr (field_condition_and (finite_range_coeff_1 c.G) (finite_range_coeff_1 c.h)) (by simp [forall_and])
  have h2 : subring_valuation_condition fun R : Subring K =>
      ∃ p ∈ ({deriv_coordinate_ratio c.G, derivative c.G, fde_100 c.G} : Set K[X][Y]), subring_element_condition (c.ring R) (c.val p) :=
    subring_condition_exists fun _ => field_condition_and (subring_condition_const _) (subring_condition_generated_mem _ _)
  have h3 : subring_valuation_condition fun R : Subring K => ∀ j, c.sum_abs_log_finite_places_le = some j → subring_element_condition (c.ring R) (c.val (derivative c.G)) ∧
      (∀ y ∈ ({c.φ, c.z, (c.val c.h)⁻¹} : Set L), (Q j).1 y ≤ 1 ∧ (Q j).ev y ∈ R) ∧
      (c.z - algebraMap K L ((Q j).ev c.z)) / c.alg_hom_eq_of_separable_pow Q ∈ c.ring R :=
    subring_valuation_forall fun j => subring_condition_imp fun _ => field_condition_and (subring_condition_generated_mem _ _) (field_condition_and (subring_valuation_condition_forall {c.φ, c.z, (c.val c.h)⁻¹}
      (fun _ => subring_condition_imp fun _ => field_condition_and (subring_condition_const _) (exists_finite_subfield_witness _)) fun y hy _ h => absurd (by simpa using h) hy)
      (exists_finite_vanishing_test_1 _ _))
  exact projective_specialization_bound (field_condition_and h1 (field_condition_and h2 h3)) (fun _ h => ⟨h.coeff, h.nodal, h.point⟩) fun _ _ h a =>
    ⟨h.tr, h.monic, h.degree, h.root, h.top, a.1, h.ne, a.2.1, h.off, a.2.2⟩

theorem family_window_subring_condition (d : Derivation K L L) (k : ℕ) (Δ : ApproximateRootTranslations K L m) :
    subring_valuation_condition fun R : Subring K => Δ.Num_100 R Q d k := by
  have h1 : subring_valuation_condition fun R : Subring K => ∀ b, bounded_adjoin_representation R Δ.e (Δ.u b) ∧ Δ.φ b ∈ Δ.ring R b :=
    subring_valuation_forall fun _ => field_condition_and (exists_spanning_family_in_set _ _) (exists_finite_vanishing_test_1 _ _)
  have h2 : subring_valuation_condition fun R : Subring K => ∀ b i, Δ.e i / Δ.u b ∈ preserves_product_and_polynomial_of_approx R (Δ.φ b) :=
    subring_valuation_forall fun _ => subring_valuation_forall fun _ => approximation_subring_condition _ _
  have h3 : subring_valuation_condition fun R : Subring K => ∀ b, ∀ c ∈ Δ.exists_curve_derivation_bound b, c.φ = Δ.φ b ∧ c.Num_100 R Q ∧ c.z ∈ Δ.ring R b ∧
      (∀ i, Δ.e i / Δ.u b ∈ c.ring R) ∧ subring_element_condition (c.ring R) (Δ.u b / c.log_abs_eq_neg_weight_mul_ord Q d ^ k) :=
    subring_valuation_forall fun _ => subring_condition_finset_forall _ fun c => field_condition_and (subring_condition_const _) (field_condition_and (prime_power_window_subring_condition Q c) (field_condition_and (exists_finite_vanishing_test_1 _ _)
      (field_condition_and (subring_valuation_forall fun _ => exists_finite_vanishing_test_1 _ _) (subring_condition_generated_mem _ _))))
  have h4 : subring_valuation_condition fun R : Subring K => ∀ b, ∃ β : AnalyticLocalSection K L m → L, (∀ c, β c ∈ Δ.ring R b) ∧
      ∑ c ∈ Δ.exists_curve_derivation_bound b, β c * c.val c.h = 1 := by
    refine subring_valuation_forall fun b => subring_valuation_condition_congr (subring_condition_exists fun β : AnalyticLocalSection K L m → L => field_condition_and (subring_condition_finset_forall (Δ.exists_curve_derivation_bound b)
      fun c => exists_finite_vanishing_test_1 (Set.range fun i => Δ.e i / Δ.u b) (β c))
      (subring_condition_const (∑ c ∈ Δ.exists_curve_derivation_bound b, β c * c.val c.h = 1))) fun R => ⟨fun ⟨β, a, e⟩ => ⟨β, fun c _ => a c, e⟩, ?_⟩
    rintro ⟨β, a, e⟩
    refine ⟨fun c => if c ∈ Δ.exists_curve_derivation_bound b then β c else 0, fun c => ?_, e ▸ Finset.sum_congr rfl fun c hc => by simp [hc]⟩
    beta_reduce
    split_ifs with hc
    exacts [a c hc, zero_mem _]
  refine projective_specialization_bound (field_condition_and h1 (field_condition_and h2 (field_condition_and h3 (field_condition_and h4 (field_condition_and ?_ ?_)))))
    (fun _ h => ⟨h.mem, h.integral, h.exists_chart_for_parameter_fiber, h.cover, h.discr, h.dual⟩) fun _ _ h a =>
    ⟨h.tr, h.indep, h.span, a.1, a.2.1, h.normal, a.2.2.1, a.2.2.2.1, a.2.2.2.2.1, a.2.2.2.2.2⟩
  · exact subring_valuation_forall fun _ => subring_condition_exists fun _ => subring_condition_exists fun _ => subring_condition_exists fun _ =>
      field_condition_and (subring_valuation_forall fun _ => exists_finite_vanishing_test_1 _ _) (field_condition_and (subring_condition_const _) (subring_element_principle _))
  · exact subring_condition_exists fun _ => subring_condition_exists fun _ => subring_condition_exists fun _ =>
      field_condition_and (subring_valuation_forall fun _ => exists_finite_vanishing_test_1 _ _) (field_condition_and (subring_condition_const _) (subring_element_principle _))

end w_arith.UniformTestBounds.PolynomialGenerators_1
