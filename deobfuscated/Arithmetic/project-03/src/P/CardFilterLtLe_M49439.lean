module
public import P.DyadicScaleBounds_M53251

@[expose] public section

noncomputable section
namespace w_arith.Roth_1.NaturalScalarFamilyCondition
open MvPolynomial

theorem weight_fin_pair (a b : ℕ) (d : Fin 2 →₀ ℕ) :
    Finsupp.weight (w_arith.Roth_1.wt a b) d = d 0 * a + d 1 * b := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp [Fin.sum_univ_two, w_arith.Roth_1.wt]

def bounded_exponents (a b u : ℕ) : Finset (Fin 2 →₀ ℕ) :=
  (((Finset.range (u + 1)) ×ˢ (Finset.range (u + 1))).image
    fun q => Finsupp.single 0 q.1 + Finsupp.single 1 q.2).filter
      fun d => Finsupp.weight (w_arith.Roth_1.wt a b) d = u

theorem mem_weight_slice_iff {a b u : ℕ} (ha : 0 < a) (hb : 0 < b) (d : Fin 2 →₀ ℕ) :
    d ∈ bounded_exponents a b u ↔ Finsupp.weight (w_arith.Roth_1.wt a b) d = u := by
  unfold bounded_exponents
  rw [Finset.mem_filter, Finset.mem_image]
  refine ⟨fun h => h.2, fun h => ⟨⟨(d 0, d 1), ?_, ?_⟩, h⟩⟩
  · rw [weight_fin_pair] at h
    have h0 := Nat.le_mul_of_pos_right (d 0) ha
    have h1 := Nat.le_mul_of_pos_right (d 1) hb
    simp only [Finset.mem_product, Finset.mem_range]
    omega
  · refine Finsupp.ext fun i => ?_
    fin_cases i <;> simp

theorem weighted_homogeneous_eq_restrict_support (K : Type) [Field K] {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (u : ℕ) :
    weightedHomogeneousSubmodule K (w_arith.Roth_1.wt a b) u =
      restrictSupport K (↑(bounded_exponents a b u) : Set (Fin 2 →₀ ℕ)) := by
  ext f
  rw [mem_weightedHomogeneousSubmodule, mem_restrictSupport_iff]
  constructor
  · intro hf d hd
    rw [Finset.mem_coe, mem_weight_slice_iff ha hb]
    exact hf (mem_support_iff.1 hd)
  · intro hs d hd
    exact (mem_weight_slice_iff ha hb d).1 (hs (mem_support_iff.2 hd))

theorem weighted_homogeneous_finite_dimensional (K : Type) [Field K] {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (u : ℕ) :
    FiniteDimensional K (weightedHomogeneousSubmodule K (w_arith.Roth_1.wt a b) u) := by
  rw [weighted_homogeneous_eq_restrict_support K ha hb u]
  exact Module.Finite.of_basis (basisRestrictSupport K _)

theorem weighted_homogeneous_finrank_eq_card (K : Type) [Field K] {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (u : ℕ) :
    Module.finrank K (weightedHomogeneousSubmodule K (w_arith.Roth_1.wt a b) u) = (bounded_exponents a b u).card := by
  rw [weighted_homogeneous_eq_restrict_support K ha hb u, Module.finrank_eq_nat_card_basis (basisRestrictSupport K _)]
  simp

theorem card_filter_lt_le {a b w n : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : Nat.Coprime a b) :
    ((bounded_exponents a b w).filter fun d => d 0 < n * b).card ≤ n := by
  have key := Finset.card_le_card_of_injOn (s := (bounded_exponents a b w).filter fun d => d 0 < n * b)
    (t := Finset.range n) (fun d : Fin 2 →₀ ℕ => d 0 / b)
    (by
      intro d hd
      have hd' := (Finset.mem_filter.1 (Finset.mem_coe.1 hd)).2
      simp only [Finset.mem_coe, Finset.mem_range]
      exact (Nat.div_lt_iff_lt_mul hb).2 hd')
    (by
      intro d hd d' hd' heq
      have e := (Finset.mem_filter.1 (Finset.mem_coe.1 hd)).1
      have e' := (Finset.mem_filter.1 (Finset.mem_coe.1 hd')).1
      rw [mem_weight_slice_iff ha hb, weight_fin_pair] at e e'
      simp only at heq
      have hm : d 0 * a % b = d' 0 * a % b := by
        have := congrArg (· % b) (e.trans e'.symm)
        simpa [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_right] using this
      have orbit_height : d 0 % b = d' 0 % b := Nat.ModEq.cancel_right_of_coprime (Nat.coprime_comm.mp hab) hm
      have h0 : d 0 = d' 0 := by
        rw [← Nat.div_add_mod (d 0) b, ← Nat.div_add_mod (d' 0) b, heq, orbit_height]
      have h1 : d 1 = d' 1 := by
        rw [h0] at e
        exact Nat.eq_of_mul_eq_mul_right hb (by omega)
      exact Finsupp.ext (Fin.forall_fin_two.2 ⟨h0, h1⟩))
  simpa using key

theorem card_weight_fiber_le_add {a b w n : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : Nat.Coprime a b) (hw : n * b * a ≤ w) :
    (bounded_exponents a b w).card ≤ (bounded_exponents a b (w - n * b * a)).card + n := by
  have hsplit := Finset.card_filter_add_card_filter_not (s := bounded_exponents a b w) fun d => d 0 < n * b
  have hlt := card_filter_lt_le (w := w) (n := n) ha hb hab
  have has_independent_restrictions : ((bounded_exponents a b w).filter fun d => ¬ d 0 < n * b).card ≤ (bounded_exponents a b (w - n * b * a)).card := by
    refine Finset.card_le_card_of_injOn (fun d : Fin 2 →₀ ℕ => d - Finsupp.single 0 (n * b)) ?_ ?_
    · intro d hd
      obtain ⟨e, hd'⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hd)
      rw [mem_weight_slice_iff ha hb, weight_fin_pair] at e
      rw [Finset.mem_coe, mem_weight_slice_iff ha hb, weight_fin_pair]
      simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]
      rw [Finsupp.single_eq_of_ne (by decide), Nat.sub_zero, Nat.sub_mul]
      have : n * b * a ≤ d 0 * a := Nat.mul_le_mul_right a (by omega)
      omega
    · intro d hd d' hd' heq
      have h1 := (Finset.mem_filter.1 (Finset.mem_coe.1 hd)).2
      have h2 := (Finset.mem_filter.1 (Finset.mem_coe.1 hd')).2
      have l1 : Finsupp.single 0 (n * b) ≤ d := Finsupp.single_le_iff.2 (by omega)
      have exists_square_decomposition_of_quartic : Finsupp.single 0 (n * b) ≤ d' := Finsupp.single_le_iff.2 (by omega)
      simp only at heq
      rw [← tsub_add_cancel_of_le l1, ← tsub_add_cancel_of_le exists_square_decomposition_of_quartic, heq]
  omega

theorem card_weight_fiber_le {a b w n : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : Nat.Coprime a b)
    (hw : w < n * b * a) : (bounded_exponents a b w).card ≤ n := by
  have szp_100 : ((bounded_exponents a b w).filter fun d => d 0 < n * b) = bounded_exponents a b w := by
    refine Finset.filter_true_of_mem fun d hd => ?_
    rw [mem_weight_slice_iff ha hb, weight_fin_pair] at hd
    exact Nat.lt_of_mul_lt_mul_right (a := a) (by omega)
  rw [← szp_100]
  exact card_filter_lt_le ha hb hab

theorem prime_index_bound_7 : multivariate_degree_condition_23 := by
  intro p _ a b δ m w h ha hb hab height_ratio_le log_height_linear_family hh
  classical
  obtain ⟨n, hn⟩ : ∃ n, n = m * (δ / (a * b)) := ⟨_, rfl⟩
  rw [← hn]
  have hk : δ = a * b * (δ / (a * b)) := (Nat.mul_div_cancel' height_ratio_le).symm
  have hδ : m * δ = n * b * a := by
    rw [hn]
    conv_lhs => rw [hk]
    ring
  let V := weightedHomogeneousSubmodule (preserves_product_and_polynomial p) (w_arith.Roth_1.wt a b) w
  let I : Submodule (preserves_product_and_polynomial p) (local_pair_relation p) := (Ideal.span {h ^ m}).restrictScalars (preserves_product_and_polynomial p)
  let integer_index : Submodule (preserves_product_and_polynomial p) V := I.comap V.subtype
  haveI : FiniteDimensional (preserves_product_and_polynomial p) V := weighted_homogeneous_finite_dimensional (preserves_product_and_polynomial p) ha hb w
  have hV : Module.finrank (preserves_product_and_polynomial p) V = (bounded_exponents a b w).card := weighted_homogeneous_finrank_eq_card (preserves_product_and_polynomial p) ha hb w
  have hsum := Submodule.finrank_quotient_add_finrank integer_index
  have hq : Module.finrank (preserves_product_and_polynomial p) (V ⧸ integer_index) ≤ n := by
    by_cases hw : n * b * a ≤ w
    · let V' := weightedHomogeneousSubmodule (preserves_product_and_polynomial p) (w_arith.Roth_1.wt a b) (w - n * b * a)
      haveI : FiniteDimensional (preserves_product_and_polynomial p) V' := weighted_homogeneous_finite_dimensional (preserves_product_and_polynomial p) ha hb (w - n * b * a)
      have h_mem_705 : ∀ g : V', h ^ m * (g : local_pair_relation p) ∈ V := fun g => by
        rw [mem_weightedHomogeneousSubmodule]
        have := (hh.pow m).mul ((mem_weightedHomogeneousSubmodule _ _ _ _).1 g.2)
        convert this using 1
        rw [smul_eq_mul, hδ]
        omega
      let φ : V' →ₗ[preserves_product_and_polynomial p] integer_index :=
        LinearMap.codRestrict integer_index
          (LinearMap.codRestrict V ((LinearMap.mulLeft (preserves_product_and_polynomial p) (h ^ m)).comp V'.subtype) h_mem_705)
          (fun g => by
            simp only [integer_index, I, Submodule.mem_comap, Submodule.restrictScalars_mem, Submodule.coe_subtype,
              LinearMap.codRestrict_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply, Ideal.mem_span_singleton]
            exact dvd_mul_right _ _)
      have hφ : Function.Injective φ := by
        intro g g' hgg
        have e : h ^ m * (g : local_pair_relation p) = h ^ m * (g' : local_pair_relation p) := congrArg (fun x : integer_index => ((x : V) : local_pair_relation p)) hgg
        exact Subtype.ext (mul_left_cancel₀ (pow_ne_zero m log_height_linear_family) e)
      have h1 := LinearMap.finrank_le_finrank_of_injective hφ
      have h2 : Module.finrank (preserves_product_and_polynomial p) V' = (bounded_exponents a b (w - n * b * a)).card := weighted_homogeneous_finrank_eq_card (preserves_product_and_polynomial p) ha hb (w - n * b * a)
      have h3 := card_weight_fiber_le_add ha hb hab hw
      omega
    · have h3 := card_weight_fiber_le (w := w) (n := n) ha hb hab (by omega)
      omega
  obtain ⟨j, hj⟩ : ∃ j : (V ⧸ integer_index) →ₗ[preserves_product_and_polynomial p] (Fin n → preserves_product_and_polynomial p), Function.Injective j := by
    let e := (Module.finBasis (preserves_product_and_polynomial p) (V ⧸ integer_index)).equivFun
    let ext : (Fin (Module.finrank (preserves_product_and_polynomial p) (V ⧸ integer_index)) → preserves_product_and_polynomial p) →ₗ[preserves_product_and_polynomial p] (Fin n → preserves_product_and_polynomial p) :=
      LinearMap.pi fun i => if hi : (i : ℕ) < Module.finrank (preserves_product_and_polynomial p) (V ⧸ integer_index) then LinearMap.proj ⟨i, hi⟩ else 0
    refine ⟨ext ∘ₗ e.toLinearMap, fun x y hxy => e.injective (funext fun i => ?_)⟩
    have := congrFun hxy ⟨i, lt_of_lt_of_le i.2 hq⟩
    simpa [ext] using this
  let P : local_pair_relation p →ₗ[preserves_product_and_polynomial p] V := LinearMap.codRestrict V (weightedHomogeneousComponent (w_arith.Roth_1.wt a b) w)
    (fun f => (mem_weightedHomogeneousSubmodule _ _ _ _).2 (weightedHomogeneousComponent_isWeightedHomogeneous _ _))
  refine ⟨j ∘ₗ integer_index.mkQ ∘ₗ P, fun f hf hL => ?_⟩
  have h0 : j (integer_index.mkQ (P f)) = j 0 := by
    rw [map_zero]
    exact hL
  have h1 : integer_index.mkQ (P f) = 0 := hj h0
  have h2 : P f ∈ integer_index := by
    rw [← Submodule.ker_mkQ integer_index, LinearMap.mem_ker]
    exact h1
  have h3 : ((P f : V) : local_pair_relation p) = f := hf.weightedHomogeneousComponent_same
  have h4 : ((P f : V) : local_pair_relation p) ∈ I := h2
  rw [h3] at h4
  simpa [I, Submodule.restrictScalars_mem, Ideal.mem_span_singleton] using h4

end w_arith.Roth_1.NaturalScalarFamilyCondition
