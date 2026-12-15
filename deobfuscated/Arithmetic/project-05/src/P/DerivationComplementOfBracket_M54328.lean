module
public import P.EtaleSolutionOfCoarsening_M30813

@[expose] public section

noncomputable section

namespace w_arith.V.weighted_order_bound.is_surjective_mod_prime.System
open Module

variable {K ι : Type} [Field K] [Fintype ι]

def coordinate_linear_form (g : ι → K) : (ι → K) →ₗ[K] K where
  toFun y := ∑ i, g i * y i
  map_add' y z := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' c y := by simp [Finset.mul_sum, mul_left_comm]

theorem sum_mul_single_sub_smul [DecidableEq ι] (a : ι → K) (c : K) (j k : ι) :
    ∑ i, a i * (Pi.single j 1 - c • Pi.single k 1 : ι → K) i = a j - c * a k := by
  simp [Pi.single_apply, mul_sub, Finset.sum_sub_distrib, mul_comm]

theorem kernel_finrank_lt_card [DecidableEq ι] {φ : (ι → K) →ₗ[K] K} (i : ι) (hφ : φ (Pi.single i 1) ≠ 0) :
    finrank K (LinearMap.ker φ) < Fintype.card ι := by
  have h : LinearMap.ker φ ≠ ⊤ := fun h => hφ (LinearMap.mem_ker.1 (by rw [h]; exact Submodule.mem_top))
  simpa [Module.finrank_fintype_fun_eq_card] using Submodule.finrank_lt h

def radical_map_maximal_ideal_of_reduced_fibers {M : Type} [AddCommGroup M] [Module K M] (H : Submodule K M) (B : M →ₗ[K] M →ₗ[K] K) :
    Submodule K M where
  carrier := {u | u ∈ H ∧ ∀ x ∈ H, B u x = 0}
  add_mem' {u v} hu wed_100 := ⟨H.add_mem hu.1 wed_100.1, fun x hx => by simp [hu.2 x hx, wed_100.2 x hx]⟩
  zero_mem' := ⟨H.zero_mem, fun x _ => by simp⟩
  smul_mem' c u hu := ⟨H.smul_mem c hu.1, fun x hx => by simp [hu.2 x hx]⟩

theorem mem_radical_span_of_basic_open_cover {M : Type} [AddCommGroup M] [Module K M] {H : Submodule K M} {B : M →ₗ[K] M →ₗ[K] K} {u : M} :
    u ∈ radical_map_maximal_ideal_of_reduced_fibers H B ↔ u ∈ H ∧ ∀ x ∈ H, B u x = 0 := Iff.rfl

theorem restricted_radical_le_submodule {M : Type} [AddCommGroup M] [Module K M] (H : Submodule K M) (B : M →ₗ[K] M →ₗ[K] K) :
    radical_map_maximal_ideal_of_reduced_fibers H B ≤ H := fun _ hu => hu.1

theorem span_basis_coe {M κ : Type} [AddCommGroup M] [Module K M] {P : Submodule K M} (b : Basis κ K P) :
    Submodule.span K (Set.range fun a => (b a : M)) = P := by
  rw [show (fun a => (b a : M)) = P.subtype ∘ b from rfl, Set.range_comp, Submodule.span_image, b.span_eq,
    Submodule.map_subtype_top]

variable [CharZero K]

theorem log_derivative_commutator_identity (f g : K) (v h : Derivation ℚ K K) :
    g * (⁅v, h⁆ f / f) = v (g * (h f / f)) - h (g * (v f / f)) + (h g * (v f / f) - v g * (h f / f)) := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  · simp only [Derivation.commutator_apply, Derivation.leibniz, Derivation.leibniz_div, smul_eq_mul]
    field_simp
    ring

theorem derivation_pairing_expansion (f g : ι → K) (v h : Derivation ℚ K K) :
    reflected_polynomial_derivation_bound f g ⁅v, h⁆ = v (reflected_polynomial_derivation_bound f g h) - h (reflected_polynomial_derivation_bound f g v) + alternating_log_derivation_pairing f g v h := by
  simp only [reflected_polynomial_derivation_bound, alternating_log_derivation_pairing]
  rw [map_sum, map_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => log_derivative_commutator_identity (f i) (g i) v h

def derivation_eval_map (f : ι → K) : Derivation ℚ K K →ₗ[K] ι → K where
  toFun v i := v (f i) / f i
  map_add' v w := by ext i; simp [add_div]
  map_smul' c v := by ext i; simp [mul_div_assoc]

def evaluate_pluriform (g : ι → K) : Derivation ℚ K K →ₗ[K] ι → K where
  toFun v i := v (g i)
  map_add' v w := by ext i; simp
  map_smul' c v := by ext i; simp

def derivation_functional (f g : ι → K) : Derivation ℚ K K →ₗ[K] K := coordinate_linear_form g ∘ₗ derivation_eval_map f

theorem derivation_pairing_eq_1 (f g : ι → K) (v : Derivation ℚ K K) : derivation_functional f g v = reflected_polynomial_derivation_bound f g v := rfl

def derivation_bilinear_pairing (f g : ι → K) : Derivation ℚ K K →ₗ[K] Derivation ℚ K K →ₗ[K] K :=
  LinearMap.mk₂ K (alternating_log_derivation_pairing f g)
    (fun v w h => by
      simp only [alternating_log_derivation_pairing, Derivation.add_apply, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring)
    (fun c v h => by
      simp only [alternating_log_derivation_pairing, Derivation.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring)
    (fun v h k => by
      simp only [alternating_log_derivation_pairing, Derivation.add_apply, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring)
    (fun c v h => by
      simp only [alternating_log_derivation_pairing, Derivation.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring)

theorem derivation_pairing_eq (f g : ι → K) (v h : Derivation ℚ K K) :
    derivation_bilinear_pairing f g v h = alternating_log_derivation_pairing f g v h := rfl

theorem derivation_pairing_skew (f g : ι → K) (v h : Derivation ℚ K K) : derivation_bilinear_pairing f g h v = -derivation_bilinear_pairing f g v h := by
  simp only [derivation_pairing_eq, alternating_log_derivation_pairing, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

def constrained_derivations (W : Submodule K (Derivation ℚ K K)) (f g : ι → K) : Submodule K (Derivation ℚ K K) :=
  W ⊓ LinearMap.ker (derivation_functional f g)

section Kernel

variable {W : Submodule K (Derivation ℚ K K)} {f g : ι → K}

theorem mem_derivation_kernel_iff {x : Derivation ℚ K K} : x ∈ constrained_derivations W f g ↔ x ∈ W ∧ reflected_polynomial_derivation_bound f g x = 0 := by
  simp [constrained_derivations, Submodule.mem_inf, LinearMap.mem_ker, derivation_pairing_eq_1]

theorem derivation_bracket_eq_pairing (bracket : absolute_value_independence_condition) {x y : Derivation ℚ K K} (hx : x ∈ constrained_derivations W f g)
    (hy : y ∈ constrained_derivations W f g) : reflected_polynomial_derivation_bound f g ⁅x, y⁆ = derivation_bilinear_pairing f g x y :=
  bracket K ι f g x y (mem_derivation_kernel_iff.1 hx).2 (mem_derivation_kernel_iff.1 hy).2

theorem constrained_derivations_bracket_mem (bracket : absolute_value_independence_condition) (hW : derivation_subspace_condition W) {x y : Derivation ℚ K K}
    (hx : x ∈ constrained_derivations W f g) (hy : y ∈ constrained_derivations W f g) (hxy : derivation_bilinear_pairing f g x y = 0) :
    ⁅x, y⁆ ∈ constrained_derivations W f g :=
  mem_derivation_kernel_iff.2 ⟨hW x (mem_derivation_kernel_iff.1 hx).1 y (mem_derivation_kernel_iff.1 hy).1,
    by rw [derivation_bracket_eq_pairing bracket hx hy, hxy]⟩

theorem constrained_pairing_ideal (bracket : absolute_value_independence_condition) (hW : derivation_subspace_condition W) :
    derivation_subspace_condition (radical_map_maximal_ideal_of_reduced_fibers (constrained_derivations W f g) (derivation_bilinear_pairing f g)) := by
  intro u hu x hx
  rw [mem_radical_span_of_basic_open_cover] at hu hx ⊢
  have h_loc_24253 := constrained_derivations_bracket_mem bracket hW hu.1 hx.1 (hu.2 x hx.1)
  refine ⟨h_loc_24253, fun y hy => ?_⟩
  have hxy := constrained_derivations_bracket_mem bracket hW hx.1 hy (hx.2 y hy)
  have huy := constrained_derivations_bracket_mem bracket hW hu.1 hy (hu.2 y hy)
  rw [← derivation_bracket_eq_pairing bracket h_loc_24253 hy, lie_lie, ← derivation_pairing_eq_1, map_sub, derivation_pairing_eq_1,
    derivation_pairing_eq_1, derivation_bracket_eq_pairing bracket hu.1 hxy, derivation_bracket_eq_pairing bracket hx.1 huy, hu.2 _ hxy,
    hx.2 _ huy, sub_zero]

theorem derivation_vanishes_of_log_derivative_zero {i₀ : ι} (hi₀ : g i₀ = 1)
    (hsurj : ∀ y : ι → K, ∃ v ∈ W, ∀ i, v (f i) / f i = y i) {u : Derivation ℚ K K}
    (hu : u ∈ radical_map_maximal_ideal_of_reduced_fibers (constrained_derivations W f g) (derivation_bilinear_pairing f g)) (hdu : ∀ i, u (f i) / f i = 0) (j : ι) :
    u (g j) = 0 := by
  classical
  obtain ⟨v, h_le_18, wed_100⟩ := hsurj (Pi.single j 1 - g j • Pi.single i₀ 1)
  have h_mem_40 : v ∈ constrained_derivations W f g := mem_derivation_kernel_iff.2 ⟨h_le_18, by
    simp only [reflected_polynomial_derivation_bound, wed_100, sum_mul_single_sub_smul, hi₀, mul_one, sub_self]⟩
  have h := (mem_radical_span_of_basic_open_cover.1 hu).2 v h_mem_40
  rw [derivation_pairing_eq, alternating_log_derivation_pairing] at h
  simp only [hdu, wed_100, mul_zero, zero_sub, Finset.sum_neg_distrib, neg_eq_zero, sum_mul_single_sub_smul, hi₀,
    Derivation.map_one_eq_zero, sub_zero] at h
  exact h

theorem constrained_pairing_rank {i₀ : ι} (hi₀ : g i₀ = 1) (hsurj : ∀ y : ι → K, ∃ v ∈ W, ∀ i, v (f i) / f i = y i)
    (hinj : ∀ v ∈ W, (∀ i, v (f i) / f i = 0 ∧ v (g i) = 0) → v = 0) :
    FiniteDimensional K (radical_map_maximal_ideal_of_reduced_fibers (constrained_derivations W f g) (derivation_bilinear_pairing f g)) ∧
      finrank K (radical_map_maximal_ideal_of_reduced_fibers (constrained_derivations W f g) (derivation_bilinear_pairing f g)) < Fintype.card ι := by
  classical
  let R := radical_map_maximal_ideal_of_reduced_fibers (constrained_derivations W f g) (derivation_bilinear_pairing f g)
  let S := LinearMap.ker (coordinate_linear_form g)
  let φ : R →ₗ[K] S := LinearMap.codRestrict S (derivation_eval_map f ∘ₗ R.subtype) fun x =>
    LinearMap.mem_ker.2 (mem_derivation_kernel_iff.1 (mem_radical_span_of_basic_open_cover.1 x.2).1).2
  have hφ : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have h1 : derivation_eval_map f x = 0 := by simpa [φ] using congrArg (fun p : S => (p : ι → K)) hx
    exact Subtype.ext (hinj x (mem_derivation_kernel_iff.1 (mem_radical_span_of_basic_open_cover.1 x.2).1).1 fun i =>
      ⟨congrFun h1 i, derivation_vanishes_of_log_derivative_zero hi₀ hsurj x.2 (fun k => congrFun h1 k) i⟩)
  have := FiniteDimensional.of_injective φ hφ
  exact ⟨inferInstance, (LinearMap.finrank_le_finrank_of_injective hφ).trans_lt
    (kernel_finrank_lt_card i₀ (by simp [coordinate_linear_form, Pi.single_apply, hi₀]))⟩

theorem finite_dimensional_constrained_rank_le {i₀ : ι} (hi₀ : g i₀ = 1)
    (hinj : ∀ v ∈ W, (∀ i, v (f i) / f i = 0 ∧ v (g i) = 0) → v = 0) {P : Submodule K (Derivation ℚ K K)}
    (hP : P ≤ constrained_derivations W f g) : FiniteDimensional K P ∧ finrank K P + 2 ≤ 2 * Fintype.card ι := by
  classical
  let S := LinearMap.ker (coordinate_linear_form g)
  let T := LinearMap.ker (LinearMap.proj i₀ : (ι → K) →ₗ[K] K)
  let φ : P →ₗ[K] S × T :=
    (LinearMap.codRestrict S (derivation_eval_map f ∘ₗ P.subtype) fun x =>
      LinearMap.mem_ker.2 (mem_derivation_kernel_iff.1 (hP x.2)).2).prod
    (LinearMap.codRestrict T (evaluate_pluriform g ∘ₗ P.subtype) fun x =>
      LinearMap.mem_ker.2 (by simp [evaluate_pluriform, hi₀]))
  have hφ : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have h1 : derivation_eval_map f x = 0 := by simpa [φ] using congrArg (fun p : S × T => (p.1 : ι → K)) hx
    have h2 : evaluate_pluriform g x = 0 := by simpa [φ] using congrArg (fun p : S × T => (p.2 : ι → K)) hx
    exact Subtype.ext (hinj x (mem_derivation_kernel_iff.1 (hP x.2)).1 fun i => ⟨congrFun h1 i, congrFun h2 i⟩)
  have := FiniteDimensional.of_injective φ hφ
  refine ⟨inferInstance, ?_⟩
  have h := LinearMap.finrank_le_finrank_of_injective hφ
  rw [Module.finrank_prod] at h
  have hS : finrank K S < Fintype.card ι := kernel_finrank_lt_card (φ := coordinate_linear_form g) i₀ (by simp [coordinate_linear_form, Pi.single_apply, hi₀])
  have hT : finrank K T < Fintype.card ι := kernel_finrank_lt_card (φ := (LinearMap.proj i₀ : (ι → K) →ₗ[K] K)) i₀ (by simp)
  omega

theorem derivation_complement_of_bracket (bracket : absolute_value_independence_condition) {C : Submodule K (Derivation ℚ K K)} (hC : C ≤ constrained_derivations W f g)
    (hdisj : Disjoint (radical_map_maximal_ideal_of_reduced_fibers (constrained_derivations W f g) (derivation_bilinear_pairing f g)) C)
    (hsup : constrained_derivations W f g ≤ radical_map_maximal_ideal_of_reduced_fibers (constrained_derivations W f g) (derivation_bilinear_pairing f g) ⊔ C) {c : ℕ}
    {h : Fin c → Derivation ℚ K K} (hh : LinearIndependent K h) (hlo_136 : Submodule.span K (Set.range h) = C) :
    (Matrix.of fun a a' => reflected_polynomial_derivation_bound f g ⁅h a, h a'⁆).det ≠ 0 := by
  have hmem : ∀ a, h a ∈ C := fun a => hlo_136 ▸ Submodule.subset_span (Set.mem_range_self a)
  intro dif_105
  obtain ⟨z, hz, h_le_8236⟩ := Matrix.exists_vecMul_eq_zero_iff.2 dif_105
  have hxC : ∑ a, z a • h a ∈ C := C.sum_mem fun a _ => C.smul_mem _ (hmem a)
  have hxh : ∀ a', derivation_bilinear_pairing f g (∑ a, z a • h a) (h a') = 0 := by
    intro a'
    have hcol : ∑ a, z a * reflected_polynomial_derivation_bound f g ⁅h a, h a'⁆ = 0 := by
      simpa [Matrix.vecMul, dotProduct] using congrFun h_le_8236 a'
    calc derivation_bilinear_pairing f g (∑ a, z a • h a) (h a') = ∑ a, z a * derivation_bilinear_pairing f g (h a) (h a') := by
          simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
      _ = ∑ a, z a * reflected_polynomial_derivation_bound f g ⁅h a, h a'⁆ := Finset.sum_congr rfl fun a _ => by
          rw [derivation_bracket_eq_pairing bracket (hC (hmem a)) (hC (hmem a'))]
      _ = 0 := hcol
  have h_le_5673 : C ≤ LinearMap.ker (derivation_bilinear_pairing f g (∑ a, z a • h a)) :=
    hlo_136 ▸ Submodule.span_le.2 (Set.range_subset_iff.2 hxh)
  have hxR : ∑ a, z a • h a ∈ radical_map_maximal_ideal_of_reduced_fibers (constrained_derivations W f g) (derivation_bilinear_pairing f g) := by
    refine mem_radical_span_of_basic_open_cover.2 ⟨hC hxC, fun y hy => ?_⟩
    obtain ⟨r, hr, y', hy', rfl⟩ := Submodule.mem_sup.1 (hsup hy)
    rw [map_add, derivation_pairing_skew f g r, (mem_radical_span_of_basic_open_cover.1 hr).2 _ (hC hxC), neg_zero, zero_add]
    exact LinearMap.mem_ker.1 (h_le_5673 hy')
  exact hz (funext (Fintype.linearIndependent_iff.1 hh z (Submodule.disjoint_def.1 hdisj _ hxR hxC)))

end Kernel

end w_arith.V.weighted_order_bound.is_surjective_mod_prime.System

namespace w_arith.V.weighted_order_bound.is_surjective_mod_prime
open Module w_arith.V.weighted_order_bound.is_surjective_mod_prime.System

theorem finite_field_independence : absolute_value_independence_condition := by
  intro K ι _ _ _ f g v h wed_100 hh
  rw [derivation_pairing_expansion, wed_100, hh, map_zero, map_zero, sub_zero, zero_add]

theorem valued_independence_hypothesis_holds : valued_independence_hypothesis := by
  intro bracket K ι _ _ _ W f g hW ⟨i₀, hi₀⟩ hsurj hinj
  classical
  obtain ⟨h_loc_9449, h_arg_11313⟩ := constrained_pairing_rank hi₀ hsurj hinj
  set H := constrained_derivations W f g
  set R := radical_map_maximal_ideal_of_reduced_fibers H (derivation_bilinear_pairing f g)
  obtain ⟨q, hq⟩ := Submodule.exists_isCompl (R.comap H.subtype)
  set C := q.map H.subtype
  have h_loc_15655 : C ≤ H := Submodule.map_subtype_le H q
  have h_loc_1282 : R ≤ H := restricted_radical_le_submodule H _
  have h_le_4621 : H ≤ W := fun x hx => (mem_derivation_kernel_iff.1 hx).1
  have hdisj : Disjoint R C := by
    rw [Submodule.disjoint_def]
    rintro _ hxR ⟨y, polynomial_descent_of_dehomogenization, rfl⟩
    have : y = 0 := Submodule.disjoint_def.1 hq.disjoint y hxR polynomial_descent_of_dehomogenization
    simp [this]
  have hsup : H ≤ R ⊔ C := by
    intro x hx
    have hmem : (⟨x, hx⟩ : H) ∈ R.comap H.subtype ⊔ q := hq.sup_eq_top ▸ Submodule.mem_top
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 hmem
    exact Submodule.mem_sup.2 ⟨a, ha, b, ⟨b, hb, rfl⟩, by rw [← Submodule.coe_add, hab]⟩
  obtain ⟨h_loc_21902, h_arg_676⟩ := finite_dimensional_constrained_rank_le hi₀ hinj h_loc_15655
  obtain ⟨e, h_le_6316, he⟩ := hsurj (Pi.single i₀ 1)
  have h_loc_21728 : reflected_polynomial_derivation_bound f g e = 1 := by
    simp only [reflected_polynomial_derivation_bound, he]
    simp [Pi.single_apply, hi₀]
  have he0 : e ≠ 0 := by
    rintro rfl
    simp [reflected_polynomial_derivation_bound] at h_loc_21728
  let h_loc_15100 := Module.finBasis K R
  let bounded_constant := Module.finBasis K C
  let u : Fin (finrank K R) → Derivation ℚ K K := fun a => h_loc_15100 a
  let w : Fin (finrank K C) → Derivation ℚ K K := fun a => bounded_constant a
  have hu : Submodule.span K (Set.range u) = R := span_basis_coe h_loc_15100
  have hw : Submodule.span K (Set.range w) = C := span_basis_coe bounded_constant
  have h_loc_3608 : ∀ a, u a ∈ R := fun a => (h_loc_15100 a).2
  have h_loc_10218 : ∀ a, w a ∈ C := fun a => (bounded_constant a).2
  have h_mem_1577 : ∀ x, Sum.elim u w x ∈ H := by
    rintro (a | a)
    exacts [h_loc_1282 (h_loc_3608 a), h_loc_15655 (h_loc_10218 a)]
  have h_linIndep_26 : LinearIndependent K u := h_loc_15100.linearIndependent.map' R.subtype R.ker_subtype
  have h_linIndep_21 : LinearIndependent K w := bounded_constant.linearIndependent.map' C.subtype C.ker_subtype
  have h_loc_8268 : Submodule.span K (Set.range (Sum.elim u w)) = R ⊔ C := by
    rw [Set.Sum.elim_range, Submodule.span_union, hu, hw]
  have h_loc_24855 : Disjoint (R ⊔ C) (Submodule.span K {e}) := by
    rw [Submodule.disjoint_def]
    intro x hx hxe
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hxe
    have h0 := (mem_derivation_kernel_iff.1 (sup_le h_loc_1282 h_loc_15655 hx)).2
    rw [← derivation_pairing_eq_1, map_smul, derivation_pairing_eq_1, h_loc_21728, smul_eq_mul, mul_one] at h0
    rw [h0, zero_smul]
  refine ⟨finrank K R, finrank K C, Sum.elim (Sum.elim u w) fun _ => e, h_arg_11313, h_arg_676, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine (h_linIndep_26.sum_type h_linIndep_21 (by rw [hu, hw]; exact hdisj)).sum_type (linearIndependent_unique_iff.2 he0) ?_
    rw [h_loc_8268, Set.range_const]
    exact h_loc_24855
  · rw [Set.Sum.elim_range, Submodule.span_union, h_loc_8268, Set.range_const]
    refine le_antisymm (sup_le (sup_le (h_loc_1282.trans h_le_4621) (h_loc_15655.trans h_le_4621))
      (Submodule.span_le.2 (Set.singleton_subset_iff.2 h_le_6316))) fun x hx => ?_
    have hxH : x - reflected_polynomial_derivation_bound f g x • e ∈ H := mem_derivation_kernel_iff.2 ⟨W.sub_mem hx (W.smul_mem _ h_le_6316), by
      rw [← derivation_pairing_eq_1, map_sub, map_smul, derivation_pairing_eq_1, derivation_pairing_eq_1, h_loc_21728, smul_eq_mul, mul_one,
        sub_self]⟩
    have hsum := Submodule.add_mem_sup (hsup hxH)
      (Submodule.mem_span_singleton.2 ⟨reflected_polynomial_derivation_bound f g x, rfl⟩ : reflected_polynomial_derivation_bound f g x • e ∈ Submodule.span K {e})
    simpa using hsum
  · show derivation_subspace_condition (Submodule.span K (Set.range u))
    rw [hu]
    exact constrained_pairing_ideal bracket hW
  · intro x
    exact (mem_derivation_kernel_iff.1 (h_mem_1577 x)).2
  · show reflected_polynomial_derivation_bound f g e ≠ 0
    rw [h_loc_21728]
    exact one_ne_zero
  · intro a x
    exact (derivation_bracket_eq_pairing bracket (h_loc_1282 (h_loc_3608 a)) (h_mem_1577 x)).trans ((mem_radical_span_of_basic_open_cover.1 (h_loc_3608 a)).2 _ (h_mem_1577 x))
  · exact derivation_complement_of_bracket bracket h_loc_15655 hdisj hsup h_linIndep_21 hw

end w_arith.V.weighted_order_bound.is_surjective_mod_prime
