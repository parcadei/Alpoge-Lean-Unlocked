module
public import P.LocalizationRelationOfWeightedSumEqZer_M25304

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open MvPolynomial w_arith.number_field_valuation_condition_1

variable {R K ι κ θ : Type} [CommRing R] [Field K] [CharZero K] [Algebra R K]

omit [CharZero K] in
theorem localization_away_of_kernel (hinj : Function.Injective (algebraMap R K)) {h : R} (hh : h ≠ 0) :
    IsLocalization.Away h (localization_relation_of_weighted_sum_eq_zero K h) := by
  have hK : algebraMap R K h ≠ 0 := fun e => hh (hinj (by rw [e, map_zero]))
  have hmem : (algebraMap R K h)⁻¹ ∈ localization_relation_of_weighted_sum_eq_zero K h := Algebra.subset_adjoin rfl
  have key : ∀ x ∈ localization_relation_of_weighted_sum_eq_zero K h, ∃ (n : ℕ) (a : R), x * algebraMap R K h ^ n = algebraMap R K a := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      rw [Set.mem_singleton_iff.1 hx]
      exact ⟨1, 1, by rw [pow_one, inv_mul_cancel₀ hK, map_one]⟩
    | algebraMap r => exact ⟨0, r, by rw [pow_zero, mul_one]⟩
    | add x y _ _ hx hy =>
      obtain ⟨n, a, ha⟩ := hx
      obtain ⟨k, b, hb⟩ := hy
      refine ⟨n + k, a * h ^ k + b * h ^ n, ?_⟩
      rw [map_add, map_mul, map_mul, map_pow, map_pow, ← ha, ← hb]
      ring
    | mul x y _ _ hx hy =>
      obtain ⟨n, a, ha⟩ := hx
      obtain ⟨k, b, hb⟩ := hy
      refine ⟨n + k, a * b, ?_⟩
      rw [map_mul, ← ha, ← hb]
      ring
  refine IsLocalization.Away.mk h ?_ ?_ ?_
  · refine IsUnit.of_mul_eq_one ⟨_, hmem⟩ (Subtype.ext ?_)
    change algebraMap R K h * (algebraMap R K h)⁻¹ = 1
    exact mul_inv_cancel₀ hK
  · rintro ⟨x, hx⟩
    obtain ⟨n, a, ha⟩ := key x hx
    exact ⟨n, a, Subtype.ext ha⟩
  · intro a b hab
    refine ⟨0, ?_⟩
    rw [hinj (congrArg Subtype.val hab)]

omit [CharZero K] in
private theorem cutoff_le_span_relation_terms (B : Type) [CommRing B] [Algebra B K] (y : ι → K) (m : ℕ) :
    local_sq_error_cutoff_estimate B y m ≤ Submodule.span B (Set.range (relation_term_combination (m := m) y)) := by
  induction m with
  | zero =>
    rw [local_sq_error_cutoff_estimate, pow_zero, Submodule.one_eq_span]
    refine Submodule.span_mono ?_
    rintro _ rfl
    exact ⟨Fin.elim0, by simp [relation_term_combination]⟩
  | succ m ih =>
    rw [local_sq_error_cutoff_estimate, pow_succ]
    refine (mul_le_mul' ih le_rfl).trans ?_
    rw [Submodule.span_mul_span]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨_, ⟨β, rfl⟩, _, ⟨a, rfl⟩, rfl⟩
    exact Submodule.subset_span ⟨Fin.snoc β a, by simp [relation_term_combination, Fin.prod_univ_castSucc]⟩

omit [CharZero K] in
private theorem exists_factorial_coordinates (B : Type) [CommRing B] [Algebra B K] [Fintype ι] (y : ι → K) (m : ℕ)
    [Module.Projective B (local_sq_error_cutoff_estimate B y m)] :
    ∃ s : local_sq_error_cutoff_estimate B y m →ₗ[B] ((Fin m → ι) → B),
      ∀ u, ∑ γ, s u γ • (⟨relation_term_combination y γ, monomial_mem_span_1 B y γ⟩ : local_sq_error_cutoff_estimate B y m) = u := by
  let f := Fintype.linearCombination B
    (fun γ : Fin m → ι => (⟨relation_term_combination y γ, monomial_mem_span_1 B y γ⟩ : local_sq_error_cutoff_estimate B y m))
  have hf : Function.Surjective f := by
    rintro ⟨u, hu⟩
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun B).1 (cutoff_le_span_relation_terms B y m hu)
    refine ⟨c, Subtype.ext ?_⟩
    simpa [f, Fintype.linearCombination_apply] using hc
  obtain ⟨s, hs⟩ := Module.projective_lifting_property f LinearMap.id hf
  exact ⟨s, fun u => by simpa [f, Fintype.linearCombination_apply] using LinearMap.congr_fun hs u⟩

private def coordinate_tensor_condition [Fintype ι] (y : ι → K) (m : ℕ) (v : (Fin m → ι) → R) : Prop :=
  ∀ b : (Fin m → ι) → R, ∑ γ, algebraMap R K (b γ) * relation_term_combination y γ = 0 → ∑ γ, b γ * v γ = 0

omit [CharZero K] in
private theorem exists_common_power_denominator {α : Type} [Fintype α] (hinj : Function.Injective (algebraMap R K)) {h : R}
    (hh : h ≠ 0) (f : α → localization_relation_of_weighted_sum_eq_zero K h) :
    ∃ (e : ℕ) (r : α → R), ∀ a, algebraMap R K (r a) = algebraMap R K h ^ e * f a := by
  have := localization_away_of_kernel hinj hh
  obtain ⟨⟨_, e, rfl⟩, he⟩ := IsLocalization.exist_integer_multiples (Submonoid.powers h) Finset.univ f
  choose r hr using fun a => he a (Finset.mem_univ a)
  exact ⟨e, r, fun a => by simpa [Algebra.smul_def] using congrArg Subtype.val (hr a)⟩

omit [CharZero K] in
private theorem monomial_relation_descent [Fintype ι] (hinj : Function.Injective (algebraMap R K)) {h : R}
    (hh : h ≠ 0) {y : ι → K} {m : ℕ} {v : (Fin m → ι) → R} (wed_100 : coordinate_tensor_condition y m v)
    (b : (Fin m → ι) → localization_relation_of_weighted_sum_eq_zero K h) (hb : ∑ γ, (b γ : K) * relation_term_combination y γ = 0) :
    ∑ γ, (b γ : K) * algebraMap R K (v γ) = 0 := by
  rw [coordinate_tensor_condition] at wed_100
  obtain ⟨e, r, hr'⟩ := exists_common_power_denominator hinj hh b
  have hK : algebraMap R K h ^ e ≠ 0 := pow_ne_zero _ fun e => hh (hinj (by rw [e, map_zero]))
  have h1 : ∑ γ, r γ * v γ = 0 := wed_100 r (by
    simp_rw [hr', mul_assoc, ← Finset.mul_sum, hb, mul_zero])
  have h2 : algebraMap R K h ^ e * ∑ γ, (b γ : K) * algebraMap R K (v γ) = 0 := by
    rw [Finset.mul_sum]
    simp_rw [← mul_assoc, ← hr', ← map_mul, ← map_sum, h1, map_zero]
  exact (mul_eq_zero.1 h2).resolve_left hK

private def tensor_contraction {B : Type} [CommRing B] [Algebra R B] [Algebra B K] [Fintype ι] {y : ι → K} {m : ℕ}
    (s : local_sq_error_cutoff_estimate B y m →ₗ[B] ((Fin m → ι) → B)) (v : (Fin m → ι) → R) : local_sq_error_cutoff_estimate B y m →ₗ[B] B :=
  ∑ δ, algebraMap R B (v δ) • (LinearMap.proj δ ∘ₗ s)

omit [CharZero K] [Algebra R K] in
private theorem eval_eq_sum_coeff_mul {B : Type} [CommRing B] [Algebra R B] [Algebra B K] [Fintype ι] {y : ι → K}
    {m : ℕ} (s : local_sq_error_cutoff_estimate B y m →ₗ[B] ((Fin m → ι) → B)) (v : (Fin m → ι) → R) (u : local_sq_error_cutoff_estimate B y m) :
    tensor_contraction s v u = ∑ δ, algebraMap R B (v δ) * s u δ := by
  simp [tensor_contraction, LinearMap.sum_apply, Algebra.smul_def]

omit [CharZero K] in
private theorem monomial_span_relation_of_sum_zero [Fintype ι] (hinj : Function.Injective (algebraMap R K)) {h : R} (hh : h ≠ 0)
    {y : ι → K} {m : ℕ} {s : local_sq_error_cutoff_estimate (localization_relation_of_weighted_sum_eq_zero K h) y m →ₗ[localization_relation_of_weighted_sum_eq_zero K h] ((Fin m → ι) → localization_relation_of_weighted_sum_eq_zero K h)}
    (hs : ∀ u, ∑ γ, s u γ • (⟨relation_term_combination y γ, monomial_mem_span_1 _ y γ⟩ : local_sq_error_cutoff_estimate (localization_relation_of_weighted_sum_eq_zero K h) y m) = u)
    {v : (Fin m → ι) → R} (wed_100 : coordinate_tensor_condition y m v) (γ : Fin m → ι) :
    tensor_contraction s v ⟨relation_term_combination y γ, monomial_mem_span_1 _ y γ⟩ = algebraMap R _ (v γ) := by
  classical
  set x := s ⟨relation_term_combination y γ, monomial_mem_span_1 _ y γ⟩ with hx
  have h1 : ∑ δ, (x δ : K) * relation_term_combination y δ = relation_term_combination y γ := by
    have := congrArg Subtype.val (hs ⟨relation_term_combination y γ, monomial_mem_span_1 _ y γ⟩)
    simpa [Algebra.smul_def] using this
  have h2 := monomial_relation_descent hinj hh wed_100 (x - Pi.single γ 1) (by
    simp [sub_mul, Finset.sum_sub_distrib, h1, Pi.single_apply, apply_ite (fun z : localization_relation_of_weighted_sum_eq_zero K h => (z : K))])
  apply Subtype.ext
  rw [eval_eq_sum_coeff_mul]
  have h3 : ∀ δ, (((x - Pi.single γ (1 : localization_relation_of_weighted_sum_eq_zero K h)) : (Fin m → ι) → localization_relation_of_weighted_sum_eq_zero K h) δ : K) =
      x δ - if δ = γ then 1 else 0 := by
    intro δ
    by_cases e : δ = γ <;> simp [e]
  simp only [h3, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, sub_eq_zero] at h2
  simpa [mul_comm] using h2

omit [Algebra R K] in
private theorem integral_relation_of_relatively_closed (σ : K →+* K) (e : ℕ) (x : ℕ → K) (hx : ∀ d, σ (x d) = 2 ^ (d + e) * x d)
    (D : ℕ) (hs : ∑ d ∈ Finset.range D, x d = 0) : ∀ d ∈ Finset.range D, x d = 0 := by
  classical
  by_contra eva_108
  push Not at eva_108
  obtain ⟨d₀, hd₀, hx₀⟩ := eva_108
  set S := (Finset.range D).filter fun d => x d ≠ 0 with hS
  have hsum : ∑ d ∈ S, x d = 0 := by rw [hS, Finset.sum_filter_ne_zero]; exact hs
  have hinj : Function.Injective fun d : S => (2 : ℚ) ^ ((d : ℕ) + e) := by
    intro a b hab
    have : ((2 ^ ((a : ℕ) + e) : ℕ) : ℚ) = ((2 ^ ((b : ℕ) + e) : ℕ) : ℚ) := by
      push_cast
      exact hab
    exact Subtype.ext (Nat.add_right_cancel (Nat.pow_right_injective le_rfl (Nat.cast_injective this)))
  have hli : LinearIndependent ℚ fun d : S => x d :=
    Module.End.eigenvectors_linearIndependent' σ.toRatAlgHom.toLinearMap _ hinj _ fun d =>
      Module.End.hasEigenvector_iff.2 ⟨Module.End.mem_eigenspace_iff.2 (by
        rw [AlgHom.toLinearMap_apply, RingHom.toRatAlgHom_apply, hx, Rat.smul_def]
        push_cast
        rfl), (Finset.mem_filter.1 d.2).2⟩
  have h1 := Fintype.linearIndependent_iff.1 hli (fun _ => 1) (by
    simp only [one_smul]
    rw [Finset.sum_coe_sort S x]
    exact hsum) ⟨d₀, Finset.mem_filter.2 ⟨hd₀, hx₀⟩⟩
  exact one_ne_zero h1

omit [CharZero K] in
private theorem exists_scaled_coeff_sequence (σ : K →+* K) (hR : ∀ r : R, ∃ (D : ℕ) (c : ℕ → R),
      (∀ d, σ (algebraMap R K (c d)) = 2 ^ d * algebraMap R K (c d)) ∧ r = ∑ d ∈ Finset.range D, c d)
    (r : R) : ∃ c : ℕ → R, (∀ d, σ (algebraMap R K (c d)) = 2 ^ d * algebraMap R K (c d)) ∧
      ∃ D, (∀ d, D ≤ d → c d = 0) ∧ r = ∑ d ∈ Finset.range D, c d := by
  obtain ⟨D, c, hc, hr⟩ := hR r
  refine ⟨fun d => if d < D then c d else 0, fun d => ?_, D, fun d hd => by simp [not_lt.2 hd], ?_⟩
  · dsimp only
    split_ifs
    · exact hc d
    · simp
  · rw [hr]
    exact Finset.sum_congr rfl fun d hd => by simp [Finset.mem_range.1 hd]

private theorem sum_range_eq_of_tail_zero_1 {c : ℕ → R} {D D' : ℕ} (hc : ∀ d, D ≤ d → c d = 0) (h : D ≤ D') :
    ∑ d ∈ Finset.range D', c d = ∑ d ∈ Finset.range D, c d :=
  (Finset.sum_subset (Finset.range_subset_range.2 h) fun d _ hd =>
    hc d (not_lt.1 fun h' => hd (Finset.mem_range.2 h'))).symm

omit [CharZero K] in
private theorem relation_monomial_fixed (σ : K →+* K) {y : ι → K} (hy : ∀ a, σ (y a) = y a) {m : ℕ} (γ : Fin m → ι) :
    σ (relation_term_combination y γ) = relation_term_combination y γ := by
  simp [relation_term_combination, map_prod, hy]

private theorem relation_of_derivation_scaling [Fintype ι] (σ : K →+* K) {y : ι → K} (hy : ∀ a, σ (y a) = y a) {m : ℕ}
    {b : (Fin m → ι) → R} (c : (Fin m → ι) → ℕ → R)
    (hc : ∀ γ d, σ (algebraMap R K (c γ d)) = 2 ^ d * algebraMap R K (c γ d)) {D : ℕ}
    (h_ne_zero_817 : ∀ γ d, D ≤ d → c γ d = 0) (hb : ∀ γ, b γ = ∑ d ∈ Finset.range D, c γ d)
    (hrel : ∑ γ, algebraMap R K (b γ) * relation_term_combination y γ = 0) (d : ℕ) :
    ∑ γ, algebraMap R K (c γ d) * relation_term_combination y γ = 0 := by
  by_cases hd : d < D
  · refine integral_relation_of_relatively_closed σ 0 (fun d => ∑ γ, algebraMap R K (c γ d) * relation_term_combination y γ) (fun d => ?_) D
      ?_ d (Finset.mem_range.2 hd)
    · simp_rw [map_sum, map_mul, hc, relation_monomial_fixed σ hy, add_zero, Finset.mul_sum, mul_assoc]
    · rw [Finset.sum_comm]
      simp_rw [← Finset.sum_mul, ← map_sum, ← hb]
      exact hrel
  · simp [h_ne_zero_817 _ _ (not_lt.1 hd)]

private theorem graded_decomposition_of_relation [Fintype ι] (hinj : Function.Injective (algebraMap R K)) (σ : K →+* K)
    (hR : ∀ r : R, ∃ (D : ℕ) (c : ℕ → R),
      (∀ d, σ (algebraMap R K (c d)) = 2 ^ d * algebraMap R K (c d)) ∧ r = ∑ d ∈ Finset.range D, c d)
    {y : ι → K} (hy : ∀ a, σ (y a) = y a) {m : ℕ} {w : (Fin m → ι) → R} (hw : coordinate_tensor_condition y m w)
    (c : (Fin m → ι) → ℕ → R) (hc : ∀ γ d, σ (algebraMap R K (c γ d)) = 2 ^ d * algebraMap R K (c γ d))
    {D : ℕ} (h_ne_zero_817 : ∀ γ d, D ≤ d → c γ d = 0) (hwc : ∀ γ, w γ = ∑ d ∈ Finset.range D, c γ d) (d : ℕ) :
    coordinate_tensor_condition y m fun γ => c γ d := by
  intro b hb
  by_cases hd : d < D
  swap
  · simp [h_ne_zero_817 _ _ (not_lt.1 hd)]
  choose valuation_det_le_of_span hcb E hE h_loc_16184 using fun γ => exists_scaled_coeff_sequence σ hR (b γ)
  set E' := Finset.univ.sup E
  have h_loc_25223 : ∀ γ, b γ = ∑ e ∈ Finset.range E', valuation_det_le_of_span γ e := fun γ => by
    rw [h_loc_16184 γ, sum_range_eq_of_tail_zero_1 (hE γ) (Finset.le_sup (Finset.mem_univ γ))]
  have he : ∀ e, ∑ γ, valuation_det_le_of_span γ e * c γ d = 0 := by
    intro e
    have hrel := relation_of_derivation_scaling σ hy valuation_det_le_of_span hcb (fun γ e' lie_bracket_eq_zero_of_ne => hE γ e' ((Finset.le_sup
      (Finset.mem_univ γ)).trans lie_bracket_eq_zero_of_ne)) h_loc_25223 hb e
    have hk := hw _ hrel
    refine hinj ?_
    rw [map_zero]
    refine integral_relation_of_relatively_closed σ e (fun d' => algebraMap R K (∑ γ, valuation_det_le_of_span γ e * c γ d')) (fun d' => ?_) D ?_ d
      (Finset.mem_range.2 hd)
    · rw [map_sum, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun γ _ => ?_
      rw [map_mul, map_mul, hcb, hc, pow_add]
      ring
    · rw [← map_sum, Finset.sum_comm]
      simp_rw [← Finset.mul_sum, ← hwc]
      rw [hk, map_zero]
  calc ∑ γ, b γ * c γ d = ∑ γ, ∑ e ∈ Finset.range E', valuation_det_le_of_span γ e * c γ d := by simp_rw [h_loc_25223, Finset.sum_mul]
    _ = 0 := by rw [Finset.sum_comm]; simp [he]

omit [CharZero K] in
private theorem clear_denominators_of_monomial_relations [Fintype ι] (hinj : Function.Injective (algebraMap R K)) {h : R}
    {y : ι → K} {m : ℕ} (s : local_sq_error_cutoff_estimate (localization_relation_of_weighted_sum_eq_zero K h) y m →ₗ[localization_relation_of_weighted_sum_eq_zero K h] ((Fin m → ι) → localization_relation_of_weighted_sum_eq_zero K h)) (e : ℕ)
    (r : (Fin m → ι) → (Fin m → ι) → R)
    (hr : ∀ γ δ, algebraMap R K (r γ δ) =
      algebraMap R K h ^ e * (s ⟨relation_term_combination y δ, monomial_mem_span_1 _ y δ⟩ γ : K))
    (γ : Fin m → ι) : coordinate_tensor_condition y m (r γ) := by
  intro b hb
  have h0 : ∑ δ, algebraMap R (localization_relation_of_weighted_sum_eq_zero K h) (b δ) •
      (⟨relation_term_combination y δ, monomial_mem_span_1 _ y δ⟩ : local_sq_error_cutoff_estimate (localization_relation_of_weighted_sum_eq_zero K h) y m) = 0 :=
    Subtype.ext (by simpa [Algebra.smul_def] using hb)
  have h1 := congrArg (fun u => (s u γ : K)) h0
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, map_zero, Pi.zero_apply] at h1
  refine hinj ?_
  rw [map_sum, map_zero]
  simp_rw [map_mul, hr, mul_left_comm _ (algebraMap R K h ^ e), ← Finset.mul_sum]
  simp only [smul_eq_mul] at h1
  have h2 : ∑ δ, algebraMap R K (b δ) * (s ⟨relation_term_combination y δ, monomial_mem_span_1 _ y δ⟩ γ : K) = 0 := by
    simpa using h1
  rw [h2, mul_zero]

omit [CharZero K] in
private theorem monomial_span_localization_criterion [Fintype ι] [Fintype θ] {h : R} (hK : algebraMap R K h ≠ 0) {y : ι → K} {m : ℕ}
    (s : local_sq_error_cutoff_estimate (localization_relation_of_weighted_sum_eq_zero K h) y m →ₗ[localization_relation_of_weighted_sum_eq_zero K h] ((Fin m → ι) → localization_relation_of_weighted_sum_eq_zero K h))
    (hs : ∀ u, ∑ γ, s u γ • (⟨relation_term_combination y γ, monomial_mem_span_1 _ y γ⟩ : local_sq_error_cutoff_estimate (localization_relation_of_weighted_sum_eq_zero K h) y m) = u)
    (e : ℕ) (r : (Fin m → ι) × (Fin m → ι) → R)
    (hr : ∀ p, algebraMap R K (r p) =
      algebraMap R K h ^ e * (s ⟨relation_term_combination y p.2, monomial_mem_span_1 _ y p.2⟩ p.1 : K))
    (D : ℕ) (c : (Fin m → ι) × (Fin m → ι) → ℕ → R) (h_loc_7313 : ∀ p, r p = ∑ d ∈ Finset.range D, c p d)
    (t : θ → R) (w : Fin D → θ → localization_relation_of_weighted_sum_eq_zero K h)
    (hw : ∀ d : Fin D, ∑ a, (w d a : K) * algebraMap R K (t a) ^ (D - (d : ℕ)) = 1)
    (u : local_sq_error_cutoff_estimate (localization_relation_of_weighted_sum_eq_zero K h) y m) :
    (u : K) = ∑ γ, ∑ d : Fin D, ∑ a, (tensor_contraction s (fun δ => t a ^ (D - (d : ℕ)) * c (γ, δ) d) u : K) *
      ((algebraMap R K h)⁻¹ ^ e * w d a) * relation_term_combination y γ := by
  have hq : (algebraMap R K h)⁻¹ ^ e * algebraMap R K h ^ e = 1 := by
    rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hK)]
  have coefficient_linear_map_3 : ∀ γ, ∑ δ, (s u δ : K) * (s ⟨relation_term_combination y δ, monomial_mem_span_1 _ y δ⟩ γ : K) = s u γ := by
    intro γ
    have := congrArg (fun x => (s x γ : K)) (hs u)
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
    simpa using this
  have hfin : ∑ γ, (s u γ : K) * relation_term_combination y γ = u := by
    simpa [Algebra.smul_def] using congrArg Subtype.val (hs u)
  have hγ : ∀ γ, ∑ d : Fin D, ∑ a, (tensor_contraction s (fun δ => t a ^ (D - (d : ℕ)) * c (γ, δ) d) u : K) *
      ((algebraMap R K h)⁻¹ ^ e * w d a) = s u γ := by
    intro γ
    have hX : ∀ (d : Fin D) a, (tensor_contraction s (fun δ => t a ^ (D - (d : ℕ)) * c (γ, δ) d) u : K) =
        algebraMap R K (t a) ^ (D - (d : ℕ)) * ∑ δ, algebraMap R K (c (γ, δ) d) * s u δ := by
      intro d a
      rw [eval_eq_sum_coeff_mul]
      simp [Finset.mul_sum, mul_assoc]
    calc _ = ∑ d : Fin D, (algebraMap R K h)⁻¹ ^ e * ∑ δ, algebraMap R K (c (γ, δ) d) * s u δ := by
          refine Finset.sum_congr rfl fun d _ => ?_
          simp_rw [hX]
          rw [← mul_one ((algebraMap R K h)⁻¹ ^ e * _), ← hw d, Finset.mul_sum]
          exact Finset.sum_congr rfl fun a _ => by ring
      _ = (algebraMap R K h)⁻¹ ^ e * ∑ δ, algebraMap R K (r (γ, δ)) * s u δ := by
          rw [← Finset.mul_sum, Finset.sum_comm]
          congr 1
          refine Finset.sum_congr rfl fun δ _ => ?_
          rw [← Finset.sum_mul, h_loc_7313 (γ, δ), map_sum]
          congr 1
          exact Fin.sum_univ_eq_sum_range (fun d => algebraMap R K (c (γ, δ) d)) D
      _ = ∑ δ, (s u δ : K) * (s ⟨relation_term_combination y δ, monomial_mem_span_1 _ y δ⟩ γ : K) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun δ _ => ?_
          rw [hr (γ, δ)]
          linear_combination (s u δ * s ⟨relation_term_combination y δ, monomial_mem_span_1 _ y δ⟩ γ : K) * hq
      _ = _ := coefficient_linear_map_3 γ
  rw [← hfin]
  simp_rw [← Finset.sum_mul, hγ]

omit [Algebra R K] in
private theorem exists_partition_of_unity_pow {A : Type} [CommRing A] [Fintype θ] (t : θ → A)
    (hlo_136 : Ideal.span (Set.range t) = ⊤) (n : ℕ) : ∃ w : θ → A, ∑ a, w a * t a ^ n = 1 := by
  have h1 : Ideal.span (Set.range fun a => t a ^ n) = ⊤ := by
    rw [← Ideal.span_pow_eq_top _ hlo_136 n, ← Set.range_comp]
    rfl
  exact Ideal.mem_span_range_iff_exists_fun.1 (h1 ▸ Submodule.mem_top)

omit [CharZero K] in
private theorem inv_pow_mem_localization_away (h : R) (e : ℕ) : (algebraMap R K h)⁻¹ ^ e ∈ localization_relation_of_weighted_sum_eq_zero K h := by
  have hmem : (algebraMap R K h)⁻¹ ∈ localization_relation_of_weighted_sum_eq_zero K h := Algebra.subset_adjoin rfl
  exact pow_mem hmem e

omit [CharZero K] in
private theorem monomial_span_relation_lift [Fintype ι] [Fintype θ] {h : R} (hK : algebraMap R K h ≠ 0) {y : ι → K} {m : ℕ}
    (s : local_sq_error_cutoff_estimate (localization_relation_of_weighted_sum_eq_zero K h) y m →ₗ[localization_relation_of_weighted_sum_eq_zero K h] ((Fin m → ι) → localization_relation_of_weighted_sum_eq_zero K h))
    (hs : ∀ u, ∑ γ, s u γ • (⟨relation_term_combination y γ, monomial_mem_span_1 _ y γ⟩ : local_sq_error_cutoff_estimate (localization_relation_of_weighted_sum_eq_zero K h) y m) = u)
    (e : ℕ) (r : (Fin m → ι) × (Fin m → ι) → R)
    (hr : ∀ p, algebraMap R K (r p) =
      algebraMap R K h ^ e * (s ⟨relation_term_combination y p.2, monomial_mem_span_1 _ y p.2⟩ p.1 : K))
    (D : ℕ) (c : (Fin m → ι) × (Fin m → ι) → ℕ → R) (h_loc_7313 : ∀ p, r p = ∑ d ∈ Finset.range D, c p d)
    (t : θ → R) (hlo_136 : Ideal.span (Set.range fun a => algebraMap R (localization_relation_of_weighted_sum_eq_zero K h) (t a)) = ⊤) :
    ∃ h_loc_15320 : (Fin m → ι) × Fin D × θ → local_sq_error_cutoff_estimate (localization_relation_of_weighted_sum_eq_zero K h) y m, ∀ u,
      u = ∑ x, tensor_contraction s (fun δ => t x.2.2 ^ (D - (x.2.1 : ℕ)) * c (x.1, δ) x.2.1) u • h_loc_15320 x := by
  choose w hw using fun d : Fin D => exists_partition_of_unity_pow _ hlo_136 (D - (d : ℕ))
  have hw' : ∀ d : Fin D, ∑ a, (w d a : K) * algebraMap R K (t a) ^ (D - (d : ℕ)) = 1 := fun d => by
    simpa using congrArg Subtype.val (hw d)
  refine ⟨fun x => (⟨(algebraMap R K h)⁻¹ ^ e, inv_pow_mem_localization_away h e⟩ * w x.2.1 x.2.2) •
    ⟨relation_term_combination y x.1, monomial_mem_span_1 _ y x.1⟩, fun u => ?_⟩
  apply Subtype.ext
  rw [monomial_span_localization_criterion hK s hs e r hr D c h_loc_7313 t w hw' u, Fintype.sum_prod_type, Submodule.coe_sum]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [Fintype.sum_prod_type, Submodule.coe_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Submodule.coe_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp [Algebra.smul_def, mul_assoc]

theorem graded_decomposition_of_scaling_action [Fintype ι] [Finite κ] [Finite θ] (hinj : Function.Injective (algebraMap R K))
    (σ : K →+* K) (hR : ∀ r : R, ∃ (D : ℕ) (c : ℕ → R),
      (∀ d, σ (algebraMap R K (c d)) = 2 ^ d * algebraMap R K (c d)) ∧ r = ∑ d ∈ Finset.range D, c d)
    (y : ι → K) (hy : ∀ a, σ (y a) = y a) (h : κ → R) (hh : ∀ i, h i ≠ 0) (t : θ → R)
    (ht : ∀ a, σ (algebraMap R K (t a)) = 2 * algebraMap R K (t a))
    (hlo_136 : ∀ i, Ideal.span (Set.range fun a => algebraMap R (localization_relation_of_weighted_sum_eq_zero K (h i)) (t a)) = ⊤) (m : ℕ)
    (hp : ∀ i, Module.Projective (localization_relation_of_weighted_sum_eq_zero K (h i)) (local_sq_error_cutoff_estimate (localization_relation_of_weighted_sum_eq_zero K (h i)) y m)) :
    ∃ (n d : ℕ) (v : Fin n → (Fin m → ι) → R)
      (l : ∀ i, Fin n → local_sq_error_cutoff_estimate (localization_relation_of_weighted_sum_eq_zero K (h i)) y m →ₗ[localization_relation_of_weighted_sum_eq_zero K (h i)] localization_relation_of_weighted_sum_eq_zero K (h i)),
      (∀ j γ, σ (algebraMap R K (v j γ)) = 2 ^ d * algebraMap R K (v j γ)) ∧
      (∀ i j γ, l i j ⟨relation_term_combination y γ, monomial_mem_span_1 _ _ _⟩ = algebraMap R _ (v j γ)) ∧
      ∀ i, ∃ s : Fin n → local_sq_error_cutoff_estimate (localization_relation_of_weighted_sum_eq_zero K (h i)) y m, ∀ u, u = ∑ j, l i j u • s j := by
  classical
  have := Fintype.ofFinite κ
  have := Fintype.ofFinite θ
  choose s hs using fun i => by
    haveI := hp i
    exact exists_factorial_coordinates (localization_relation_of_weighted_sum_eq_zero K (h i)) y m
  choose e r hr using fun i => exists_common_power_denominator hinj (hh i)
    fun p : (Fin m → ι) × (Fin m → ι) => s i ⟨relation_term_combination y p.2, monomial_mem_span_1 _ y p.2⟩ p.1
  have hk : ∀ i γ, coordinate_tensor_condition y m fun δ => r i (γ, δ) :=
    fun i γ => clear_denominators_of_monomial_relations hinj (s i) (e i) (fun γ δ => r i (γ, δ)) (fun γ δ => hr i (γ, δ)) γ
  choose c hc Dc h_loc_1476 hrc using fun p : κ × (Fin m → ι) × (Fin m → ι) => exists_scaled_coeff_sequence σ hR (r p.1 p.2)
  set D := Finset.univ.sup Dc with hD
  have h_loc_9491 : ∀ p d, D ≤ d → c p d = 0 := fun p d hd => h_loc_1476 p d ((Finset.le_sup (Finset.mem_univ p)).trans hd)
  have h_loc_7313 : ∀ p, r p.1 p.2 = ∑ d ∈ Finset.range D, c p d := fun p => by
    rw [hrc p, sum_range_eq_of_tail_zero_1 (h_loc_1476 p) (Finset.le_sup (Finset.mem_univ p))]
  have h_cont_126 : ∀ i γ d, coordinate_tensor_condition y m fun δ => c (i, γ, δ) d := fun i γ d =>
    graded_decomposition_of_relation hinj σ hR hy (hk i γ) (fun δ d => c (i, γ, δ) d) (fun δ d => hc _ d)
      (fun δ d hd => h_loc_9491 _ d hd) (fun δ => h_loc_7313 (i, γ, δ)) d
  let T := κ × (Fin m → ι) × Fin D × θ
  let h_loc_13373 : T → (Fin m → ι) → R := fun x δ => t x.2.2.2 ^ (D - x.2.2.1) * c (x.1, x.2.1, δ) x.2.2.1
  have h_loc_17048 : ∀ x, coordinate_tensor_condition y m (h_loc_13373 x) := by
    intro x b hb
    have := h_cont_126 x.1 x.2.1 x.2.2.1 b hb
    simp only [h_loc_13373, mul_left_comm _ (t x.2.2.2 ^ _), ← Finset.mul_sum, this, mul_zero]
  have exists_weighted_homogeneous_monic_relation : ∀ x γ, σ (algebraMap R K (h_loc_13373 x γ)) = 2 ^ D * algebraMap R K (h_loc_13373 x γ) := by
    intro x γ
    simp only [h_loc_13373, map_mul, map_pow, ht, hc, mul_pow]
    rw [show (2 : K) ^ D = 2 ^ (D - x.2.2.1) * 2 ^ (x.2.2.1 : ℕ) by
      rw [← pow_add, Nat.sub_add_cancel x.2.2.1.2.le]]
    ring
  let eT := Fintype.equivFin T
  refine ⟨Fintype.card T, D, fun j => h_loc_13373 (eT.symm j), fun i j => tensor_contraction (s i) (h_loc_13373 (eT.symm j)),
    fun j γ => exists_weighted_homogeneous_monic_relation _ γ, fun i j γ => monomial_span_relation_of_sum_zero hinj (hh i) (hs i) (h_loc_17048 _) γ, fun i => ?_⟩
  have hK : algebraMap R K (h i) ≠ 0 := fun e => hh i (hinj (by rw [e, map_zero]))
  obtain ⟨h_loc_15320, h_loc_23778⟩ := monomial_span_relation_lift hK (s i) (hs i) (e i) (r i) (hr i) D (fun p => c (i, p))
    (fun p => h_loc_7313 (i, p)) t (hlo_136 i)
  refine ⟨fun j => if (eT.symm j).1 = i then h_loc_15320 (eT.symm j).2 else 0, fun u0 => ?_⟩
  rw [Equiv.sum_comp eT.symm (fun x => tensor_contraction (s i) (h_loc_13373 x) u0 • if x.1 = i then h_loc_15320 x.2 else 0),
    Fintype.sum_prod_type, Fintype.sum_eq_single i fun i' hi' => Finset.sum_eq_zero fun x _ => by simp [hi']]
  refine (h_loc_23778 u0).trans (Finset.sum_congr rfl fun x _ => ?_)
  simp [h_loc_13373]

end w_arith.AbelianHeights_1
