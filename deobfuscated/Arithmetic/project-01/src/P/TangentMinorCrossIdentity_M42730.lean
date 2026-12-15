module
public import P.LiftOfValuationAndNonresonance_M38405

noncomputable section
namespace w_arith.AbelianHeights_1.Dual
namespace ideal_norm_bound_3
open Matrix Complex

variable {g M : ℕ}

def ideal_power_representative (a : IterateUpperBound g M) : Fin g ⊕ Fin g → ℤ := fun j => ((a j).val : ℤ)

theorem cast_ideal_power_representative (hM : 0 < M) (a : IterateUpperBound g M) (j : Fin g ⊕ Fin g) :
    ((ideal_power_representative a j : ℤ) : ZMod (M ^ 2)) = a j := by
  haveI : NeZero (M ^ 2) := ⟨pow_ne_zero 2 hM.ne'⟩
  simp [ideal_power_representative]

theorem rounded_index_bound_of_not_mem (hM : 0 < M) (a : IterateUpperBound g M) :
    (fun j => ((ideal_power_representative a j : ℤ) : ZMod (M ^ 2))) = a :=
  funext (cast_ideal_power_representative hM a)

theorem square_dvd_scaled_representative (hM : 0 < M) (n : Fin g ⊕ Fin g → ℤ) (j : Fin g ⊕ Fin g) :
    ((M ^ 2 : ℕ) : ℤ) ∣ ideal_power_representative (M := M) (fun j => (n j : ZMod (M ^ 2))) j - n j := by
  haveI : NeZero (M ^ 2) := ⟨pow_ne_zero 2 hM.ne'⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [cast_ideal_power_representative hM]
  simp

theorem dvd_representative_add_sub (hM : 0 < M) (a b : IterateUpperBound g M) (j : Fin g ⊕ Fin g) :
    ((M ^ 2 : ℕ) : ℤ) ∣ ideal_power_representative (a + b) j - (ideal_power_representative a j + ideal_power_representative b j) := by
  haveI : NeZero (M ^ 2) := ⟨pow_ne_zero 2 hM.ne'⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  simp [cast_ideal_power_representative hM]

theorem period_translation_formula (τ : Matrix (Fin g) (Fin g) ℂ) (q q' : Fin g ⊕ Fin g → ℚ) :
    eve_101 τ (q + q') = eve_101 τ q + eve_101 τ q' := by
  unfold eve_101
  rw [← mulVec_add]
  congr 1
  funext j
  simp

theorem period_scale_sub (τ : Matrix (Fin g) (Fin g) ℂ) (q q' : Fin g ⊕ Fin g → ℚ) :
    eve_101 τ (q - q') = eve_101 τ q - eve_101 τ q' := by
  unfold eve_101
  rw [← mulVec_sub]
  congr 1
  funext j
  simp

theorem period_map_neg (τ : Matrix (Fin g) (Fin g) ℂ) (q : Fin g ⊕ Fin g → ℚ) :
    eve_101 τ (-q) = -eve_101 τ q := by
  unfold eve_101
  rw [← mulVec_neg]
  congr 1
  funext j
  simp

theorem scale_difference_relation (hM : 0 < M) (τ : Matrix (Fin g) (Fin g) ℂ) {a n : Fin g ⊕ Fin g → ℤ}
    (h : ∀ j, ((M ^ 2 : ℕ) : ℤ) ∣ a j - n j) :
    FlatGradedFrame τ M (eve_101 τ (fun j => (a j : ℚ) / M) - eve_101 τ (fun j => (n j : ℚ) / M)) := by
  choose k hk using h
  refine ⟨k, ?_⟩
  rw [← period_scale_sub]
  congr 1
  funext j
  have hM' : (M : ℚ) ≠ 0 := by exact_mod_cast hM.ne'
  have e : (a j : ℚ) - n j = (M : ℚ) * ((M : ℚ) * k j) := by
    have := hk j
    push_cast at this
    rw [← Int.cast_sub, this]
    push_cast
    ring
  simp only [Pi.sub_apply]
  rw [div_sub_div_same, e, mul_div_cancel_left₀ _ hM']

theorem characteristic_eq_of_congruent (hM : 0 < M) {n n' : Fin g ⊕ Fin g → ℤ} (h : ∀ j, (M : ℤ) ∣ n j - n' j) :
    characteristic_of_int_vector hM n = characteristic_of_int_vector hM n' := by
  obtain ⟨k, rfl⟩ : ∃ k, M = k + 1 := ⟨M - 1, by omega⟩
  have e : ∀ m m' : ℤ, ((k + 1 : ℕ) : ℤ) ∣ m - m' → (Fin.intCast m : Fin (k + 1)) = Fin.intCast m' :=
    fun m m' hm => ((ZMod.intCast_eq_intCast_iff_dvd_sub m' m (k + 1)).2 hm).symm
  simp only [characteristic_of_int_vector, Prod.mk.injEq]
  exact ⟨funext fun i => e _ _ (h _), funext fun i => e _ _ (h _)⟩

theorem characteristic_eq_standard_of_dvd (hM : 0 < M) {n : Fin g ⊕ Fin g → ℤ} (h : ∀ j, (M : ℤ) ∣ n j) :
    characteristic_of_int_vector hM n = standard_derivation_conditions hM := by
  rw [characteristic_eq_of_congruent hM (n' := 0) (by simpa using h)]
  obtain ⟨k, rfl⟩ : ∃ k, M = k + 1 := ⟨M - 1, by omega⟩
  simp only [characteristic_of_int_vector, standard_derivation_conditions, Pi.zero_apply, Prod.mk.injEq]
  constructor <;> funext i <;> apply Fin.ext <;> simp [Fin.intCast_def'] <;>
    exact (Int.cast_zero : ((0 : ℤ) : ZMod (k + 1)) = 0)

theorem dual_pairing_skew (a b : Fin g ⊕ Fin g → ℚ) : conjugate_dual_list_criterion a b = -conjugate_dual_list_criterion b a := by
  simp only [conjugate_dual_list_criterion, ← Finset.sum_neg_distrib]
  congr 1
  funext i
  ring

theorem scaled_dual_pairing_skew (a b : Fin g ⊕ Fin g → ℤ) :
    conjugate_dual_list_criterion (fun j => (a j : ℚ) / M) (fun j => (b j : ℚ)) =
      -conjugate_dual_list_criterion (fun j => (b j : ℚ) / M) (fun j => (a j : ℚ)) := by
  simp only [conjugate_dual_list_criterion, ← Finset.sum_neg_distrib]
  congr 1
  funext i
  ring

theorem integral_coordinates_of_integral_pairings (v : Fin g ⊕ Fin g → ℚ)
    (h : ∀ e : Fin g ⊕ Fin g → ℤ, ∃ k : ℤ, conjugate_dual_list_criterion v (fun j => (e j : ℚ)) = k) (j : Fin g ⊕ Fin g) :
    ∃ k : ℤ, v j = k := by
  rcases j with i | i
  · obtain ⟨k, hk⟩ := h fun j => if j = .inr i then 1 else 0
    refine ⟨k, ?_⟩
    simpa [conjugate_dual_list_criterion] using hk
  · obtain ⟨k, hk⟩ := h fun j => if j = .inl i then 1 else 0
    refine ⟨-k, ?_⟩
    simp [conjugate_dual_list_criterion] at hk
    push_cast
    linarith

theorem exists_preimage_exp_rational [Algebra base_field ℂ] (q : ℚ) :
    ∃ ζ : base_field, algebraMap base_field ℂ ζ = exp (2 * Real.pi * I * q) := by
  have hw : exp (2 * Real.pi * I * q) ^ q.den = 1 := by
    rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
    refine ⟨q.num, ?_⟩
    have : (q : ℂ) * q.den = q.num := by exact_mod_cast Rat.mul_den_eq_num q
    linear_combination (2 * Real.pi * I) * this
  haveI : NeZero q.den := ⟨q.den_nz⟩
  haveI : NeZero ((q.den : ℕ) : base_field) := ⟨by exact_mod_cast q.den_nz⟩
  obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_root (Polynomial.cyclotomic q.den base_field)
    (Polynomial.degree_cyclotomic_pos q.den base_field q.den_pos).ne'
  have hprim : IsPrimitiveRoot ζ q.den := Polynomial.isRoot_cyclotomic_iff.mp hζ
  obtain ⟨i, -, hi⟩ := (hprim.map_of_injective (algebraMap base_field ℂ).injective).eq_pow_of_pow_eq_one hw
  exact ⟨ζ ^ i, by rw [map_pow, hi]⟩

def period_subgroup_locus (g M : ℕ) : AddSubgroup (IterateUpperBound g M) where
  carrier := {a | M • a = 0}
  add_mem' {a b} ha hb := by
    show M • (a + b) = 0
    rw [smul_add, show M • a = 0 from ha, show M • b = 0 from hb, add_zero]
  zero_mem' := smul_zero _
  neg_mem' {a} ha := by
    show M • -a = 0
    rw [smul_neg, show M • a = 0 from ha, neg_zero]

theorem mem_period_subgroup_iff_dvd (hM : 0 < M) (n : Fin g ⊕ Fin g → ℤ) :
    (fun j => (n j : ZMod (M ^ 2))) ∈ period_subgroup_locus g M ↔ ∀ j, (M : ℤ) ∣ n j := by
  haveI : NeZero (M ^ 2) := ⟨pow_ne_zero 2 hM.ne'⟩
  show M • (fun j => (n j : ZMod (M ^ 2))) = 0 ↔ _
  rw [funext_iff]
  refine forall_congr' fun j => ?_
  simp only [Pi.smul_apply, Pi.zero_apply, nsmul_eq_mul]
  rw [show ((M : ZMod (M ^ 2)) * (n j : ZMod (M ^ 2))) = (((M : ℤ) * n j : ℤ) : ZMod (M ^ 2)) by
      push_cast; ring, ZMod.intCast_zmod_eq_zero_iff_dvd,
    show (((M ^ 2 : ℕ) : ℤ)) = (M : ℤ) * M by push_cast; ring]
  exact Int.mul_dvd_mul_iff_left (by exact_mod_cast hM.ne')

section Field

variable [Algebra base_field ℂ] {τ : Matrix (Fin g) (Fin g) ℂ} {E : Type} [Field E] [Algebra base_field E]
  {x : Der_100 g M → E}

def tangent_minor_cross_identity (hM : 0 < M) (x : Der_100 g M → E) (a : IterateUpperBound g M) : E :=
  x (characteristic_of_int_vector hM (ideal_power_representative a))

theorem theta_eq_base_mul_eval (hM : 0 < M) (hx : x (standard_derivation_conditions hM) = 1) {z : Fin g → ℂ}
    (hθ : the_102 M τ z ≠ 0) {ev : E →ₐ[base_field] ℂ} (h : BoundedPowerSeriesSum τ x z ev) :
    the_102 M τ z (standard_derivation_conditions hM) ≠ 0 ∧
      ∀ c, the_102 M τ z c = the_102 M τ z (standard_derivation_conditions hM) * ev (x c) := by
  obtain ⟨κ, hκ⟩ := h
  have hc : ∀ c, the_102 M τ z c = κ * ev (x c) := fun c => by
    simpa using congrFun hκ c
  have h0 : the_102 M τ z (standard_derivation_conditions hM) = κ := by rw [hc, hx, map_one, mul_one]
  refine ⟨?_, fun c => by rw [h0]; exact hc c⟩
  rw [h0]
  rintro rfl
  exact hθ (funext fun c => by rw [hc]; simp)

theorem evaluation_unique_of_periodicity {z₀ : Fin g → ℂ} {h_arg_1796 : E →ₐ[base_field] ℂ}
    (huniq : ∀ (z : Fin g → ℂ) (ev : E →ₐ[base_field] ℂ), BoundedPowerSeriesSum τ x z ev → ∀ eval_sum_eq_zero_map, BoundedPowerSeriesSum τ x z eval_sum_eq_zero_map → eval_sum_eq_zero_map = ev)
    (hper : ∀ (z : Fin g → ℂ) (ev : E →ₐ[base_field] ℂ), BoundedPowerSeriesSum τ x z ev → ∀ w, BoundedPowerSeriesSum τ x w ev ↔ FlatGradedFrame τ M (z - w))
    {s s' : E ≃ₐ[base_field] E} {p p' : Fin g → ℂ}
    (hs : BoundedPowerSeriesSum τ x (z₀ + p) (h_arg_1796.comp (s : E →ₐ[base_field] E)))
    (hs' : BoundedPowerSeriesSum τ x (z₀ + p') (h_arg_1796.comp (s' : E →ₐ[base_field] E))) (hp : FlatGradedFrame τ M (p - p')) : s = s' := by
  have h1 : BoundedPowerSeriesSum τ x (z₀ + p') (h_arg_1796.comp (s : E →ₐ[base_field] E)) :=
    (hper _ _ hs _).2 (by rwa [add_sub_add_left_eq_sub])
  have h2 := huniq _ _ h1 _ hs'
  ext y
  have h3 := congrArg (fun f : E →ₐ[base_field] ℂ => f y) h2
  simp only [AlgHom.comp_apply, AlgEquiv.coe_algHom] at h3
  exact (h_arg_1796.toRingHom.injective h3).symm

variable (t : (Fin g ⊕ Fin g → ℚ) → E ≃ₐ[base_field] E)

def translate_residue_coordinates (a : IterateUpperBound g M) : E ≃ₐ[base_field] E := t fun j => (ideal_power_representative a j : ℚ) / M

theorem translation_periodicity_criterion (hM : 0 < M)
    (ht : ∀ (q : Fin g ⊕ Fin g → ℚ) (z : Fin g → ℂ) (ev : E →ₐ[base_field] ℂ), BoundedPowerSeriesSum τ x z ev →
      BoundedPowerSeriesSum τ x (z + eve_101 τ q) (ev.comp (t q : E →ₐ[base_field] E)))
    (hper : ∀ (z : Fin g → ℂ) (ev : E →ₐ[base_field] ℂ), BoundedPowerSeriesSum τ x z ev → ∀ w, BoundedPowerSeriesSum τ x w ev ↔ FlatGradedFrame τ M (z - w))
    (n : Fin g ⊕ Fin g → ℤ) {z : Fin g → ℂ} {ev : E →ₐ[base_field] ℂ} (h : BoundedPowerSeriesSum τ x z ev) :
    BoundedPowerSeriesSum τ x (z + eve_101 τ fun j => n j / M)
      (ev.comp (translate_residue_coordinates t (fun j => (n j : ZMod (M ^ 2))) : E →ₐ[base_field] E)) := by
  have h1 := ht (fun j => (ideal_power_representative (M := M) (fun j => (n j : ZMod (M ^ 2))) j : ℚ) / M) z ev h
  refine (hper _ _ h1 _).2 ?_
  rw [add_sub_add_left_eq_sub]
  exact scale_difference_relation hM τ (square_dvd_scaled_representative hM n)

theorem evaluation_translation_periodicity (hM : 0 < M)
    (ht : ∀ (q : Fin g ⊕ Fin g → ℚ) (z : Fin g → ℂ) (ev : E →ₐ[base_field] ℂ), BoundedPowerSeriesSum τ x z ev →
      BoundedPowerSeriesSum τ x (z + eve_101 τ q) (ev.comp (t q : E →ₐ[base_field] E)))
    (hper : ∀ (z : Fin g → ℂ) (ev : E →ₐ[base_field] ℂ), BoundedPowerSeriesSum τ x z ev → ∀ w, BoundedPowerSeriesSum τ x w ev ↔ FlatGradedFrame τ M (z - w))
    (huniq : ∀ (z : Fin g → ℂ) (ev : E →ₐ[base_field] ℂ), BoundedPowerSeriesSum τ x z ev → ∀ eval_sum_eq_zero_map, BoundedPowerSeriesSum τ x z eval_sum_eq_zero_map → eval_sum_eq_zero_map = ev)
    {z₀ : Fin g → ℂ} {h_arg_1796 : E →ₐ[base_field] ℂ} (h₀ : BoundedPowerSeriesSum τ x z₀ h_arg_1796) (a b : IterateUpperBound g M) (y : E) :
    translate_residue_coordinates t (a + b) y = translate_residue_coordinates t a (translate_residue_coordinates t b y) := by
  set skew_adjoint_of_hermitian_contraction : Fin g ⊕ Fin g → ℚ := fun j => (ideal_power_representative a j : ℚ) / M
  set rational_matrix_bound_of_similitude : Fin g ⊕ Fin g → ℚ := fun j => (ideal_power_representative b j : ℚ) / M
  have key : translate_residue_coordinates t (a + b) = (translate_residue_coordinates t b).trans (translate_residue_coordinates t a) := by
    have h1 := ht rational_matrix_bound_of_similitude _ _ (ht skew_adjoint_of_hermitian_contraction z₀ h_arg_1796 h₀)
    have e : h_arg_1796.comp ((translate_residue_coordinates t b).trans (translate_residue_coordinates t a) : E →ₐ[base_field] E) =
        (h_arg_1796.comp (t skew_adjoint_of_hermitian_contraction : E →ₐ[base_field] E)).comp (t rational_matrix_bound_of_similitude : E →ₐ[base_field] E) := by
      ext y
      rfl
    refine evaluation_unique_of_periodicity huniq hper (ht (fun j => (ideal_power_representative (a + b) j : ℚ) / M) z₀ h_arg_1796 h₀)
      (p' := eve_101 τ skew_adjoint_of_hermitian_contraction + eve_101 τ rational_matrix_bound_of_similitude) (by rw [e, ← add_assoc]; exact h1) ?_
    have e2 : skew_adjoint_of_hermitian_contraction + rational_matrix_bound_of_similitude = fun j => ((ideal_power_representative a j + ideal_power_representative b j : ℤ) : ℚ) / M := by
      funext j
      simp only [skew_adjoint_of_hermitian_contraction, rational_matrix_bound_of_similitude, Pi.add_apply]
      push_cast
      ring
    rw [← period_translation_formula, e2]
    exact scale_difference_relation hM τ (dvd_representative_add_sub hM a b)
  rw [key]
  rfl

theorem bounded_series_sum_translate (hM : 0 < M) (hτ : Siegel_1 τ) (hx : x (standard_derivation_conditions hM) = 1)
    (hθ : ∀ z, the_102 M τ z ≠ 0)
    (ht : ∀ (q : Fin g ⊕ Fin g → ℚ) (z : Fin g → ℂ) (ev : E →ₐ[base_field] ℂ), BoundedPowerSeriesSum τ x z ev →
      BoundedPowerSeriesSum τ x (z + eve_101 τ q) (ev.comp (t q : E →ₐ[base_field] E)))
    (hper : ∀ (z : Fin g → ℂ) (ev : E →ₐ[base_field] ℂ), BoundedPowerSeriesSum τ x z ev → ∀ w, BoundedPowerSeriesSum τ x w ev ↔ FlatGradedFrame τ M (z - w))
    (hshift : theta_translation_law) {z₀ : Fin g → ℂ} {h_arg_1796 : E →ₐ[base_field] ℂ} (h₀ : BoundedPowerSeriesSum τ x z₀ h_arg_1796)
    (n n' : Fin g ⊕ Fin g → ℤ) : ∃ (q : ℚ) (ζ : base_field), algebraMap base_field ℂ ζ = exp (2 * Real.pi * I * q) ∧
      x (characteristic_of_int_vector hM n') * translate_residue_coordinates t (fun j => (n' j : ZMod (M ^ 2))) (x (characteristic_of_int_vector hM n)) =
        algebraMap base_field E ζ * x (characteristic_of_int_vector hM (n + n')) ∧
      ∀ l : Fin g ⊕ Fin g → ℤ, (∀ j, n' j = M * l j) →
        ∃ k : ℤ, q = conjugate_dual_list_criterion (fun j => n j / M) (fun j => l j) + k := by
  obtain ⟨q, hq, hq'⟩ := hshift g M hM τ hτ n n'
  obtain ⟨ζ, hζ⟩ := exists_preimage_exp_rational q
  refine ⟨q, ζ, hζ, ?_, hq'⟩
  have v₁ := theta_eq_base_mul_eval hM hx (hθ z₀) h₀
  have v₂ := theta_eq_base_mul_eval hM hx (hθ _) (translation_periodicity_criterion t hM ht hper n' h₀)
  simp only [AlgHom.comp_apply, AlgEquiv.coe_algHom] at v₂
  apply h_arg_1796.toRingHom.injective
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, AlgHom.commutes, hζ]
  have e := hq z₀
  rw [v₂.2 (characteristic_of_int_vector hM n), v₁.2 (characteristic_of_int_vector hM n'), v₁.2 (characteristic_of_int_vector hM (n + n'))] at e
  apply mul_left_cancel₀ (mul_ne_zero v₁.1 v₂.1)
  linear_combination e

theorem theta_normalization_criterion (hM : 0 < M) (hx : x (standard_derivation_conditions hM) = 1)
    (hθ : ∀ z, the_102 M τ z ≠ 0) (h_loc_17519 : DenseRange (eve_101 τ))
    (hcont : ∀ c, Continuous fun z => the_102 M τ z c) (hsupp : ∀ c, ∃ z, the_102 M τ z c ≠ 0)
    (ht : ∀ (q : Fin g ⊕ Fin g → ℚ) (z : Fin g → ℂ) (ev : E →ₐ[base_field] ℂ), BoundedPowerSeriesSum τ x z ev →
      BoundedPowerSeriesSum τ x (z + eve_101 τ q) (ev.comp (t q : E →ₐ[base_field] E)))
    {z₀ : Fin g → ℂ} {h_arg_1796 : E →ₐ[base_field] ℂ} (h₀ : BoundedPowerSeriesSum τ x z₀ h_arg_1796) (c : Der_100 g M) : x c ≠ 0 := by
  obtain ⟨z₁, hz₁⟩ := hsupp c
  have hU : IsOpen ((fun w => z₀ + w) ⁻¹' {z | the_102 M τ z c ≠ 0}) :=
    (isOpen_compl_singleton.preimage (hcont c)).preimage (continuous_const.add continuous_id)
  obtain ⟨q, hq⟩ := h_loc_17519.exists_mem_open hU ⟨z₁ - z₀, by
    show the_102 M τ (z₀ + (z₁ - z₀)) c ≠ 0
    rwa [add_sub_cancel]⟩
  have v := theta_eq_base_mul_eval hM hx (hθ _) (ht q z₀ h_arg_1796 h₀)
  intro h0
  exact hq (by rw [v.2 c]; simp [h0])

theorem bounded_series_translate (hM : 0 < M) (hτ : Siegel_1 τ) (hx : x (standard_derivation_conditions hM) = 1)
    (hθ : ∀ z, the_102 M τ z ≠ 0)
    (ht : ∀ (q : Fin g ⊕ Fin g → ℚ) (z : Fin g → ℂ) (ev : E →ₐ[base_field] ℂ), BoundedPowerSeriesSum τ x z ev →
      BoundedPowerSeriesSum τ x (z + eve_101 τ q) (ev.comp (t q : E →ₐ[base_field] E)))
    (hper : ∀ (z : Fin g → ℂ) (ev : E →ₐ[base_field] ℂ), BoundedPowerSeriesSum τ x z ev → ∀ w, BoundedPowerSeriesSum τ x w ev ↔ FlatGradedFrame τ M (z - w))
    (hshift : theta_translation_law) {z₀ : Fin g → ℂ} {h_arg_1796 : E →ₐ[base_field] ℂ} (h₀ : BoundedPowerSeriesSum τ x z₀ h_arg_1796)
    (eva_108 : ∀ c, x c ≠ 0) (n l : Fin g ⊕ Fin g → ℤ) :
    translate_residue_coordinates t (fun j => ((M * l j : ℤ) : ZMod (M ^ 2))) (x (characteristic_of_int_vector hM n)) = x (characteristic_of_int_vector hM n) ↔
      ∃ k : ℤ, conjugate_dual_list_criterion (fun j => n j / M) (fun j => l j) = k := by
  obtain ⟨q, ζ, hζ, local_valuation_transfer_of_variable_family, hq⟩ := bounded_series_sum_translate t hM hτ hx hθ ht hper hshift h₀ n (fun j => M * l j)
  obtain ⟨k₀, hk₀⟩ := hq l fun j => rfl
  rw [characteristic_eq_standard_of_dvd hM (n := fun j => (M : ℤ) * l j) (fun j => dvd_mul_right _ _), hx, one_mul,
    characteristic_eq_of_congruent hM (n := n + fun j => (M : ℤ) * l j) (n' := n) (fun j => by simp)] at local_valuation_transfer_of_variable_family
  rw [local_valuation_transfer_of_variable_family]
  have e1 : algebraMap base_field E ζ * x (characteristic_of_int_vector hM n) = x (characteristic_of_int_vector hM n) ↔ ζ = 1 := by
    constructor
    · intro h
      have h2 : (algebraMap base_field E ζ - 1) * x (characteristic_of_int_vector hM n) = 0 := by
        rw [sub_mul, h, one_mul, sub_self]
      have h3 := (mul_eq_zero.1 h2).resolve_right (eva_108 _)
      exact (algebraMap base_field E).injective (by rw [map_one]; exact sub_eq_zero.1 h3)
    · rintro rfl
      simp
  have e2 : ζ = 1 ↔ ∃ k : ℤ, q = k := by
    rw [← (algebraMap base_field ℂ).injective.eq_iff, map_one, hζ, Complex.exp_eq_one_iff]
    constructor
    · rintro ⟨k, hk⟩
      have h2 : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
      have h3 : (q : ℂ) = k := mul_left_cancel₀ h2 (by linear_combination hk)
      exact ⟨k, by exact_mod_cast h3⟩
    · rintro ⟨k, rfl⟩
      exact ⟨k, by push_cast; ring⟩
  rw [e1, e2, hk₀]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k - k₀, by push_cast; linarith⟩
  · rintro ⟨k, hk⟩
    exact ⟨k + k₀, by push_cast; linarith⟩

theorem theta_support_of_dense_periods (hM : 0 < M) (hτ : Siegel_1 τ) (hx : x (standard_derivation_conditions hM) = 1)
    (hθ : ∀ z, the_102 M τ z ≠ 0) (hinj : Function.Injective (eve_101 τ)) (h_loc_17519 : DenseRange (eve_101 τ))
    (hcont : ∀ c, Continuous fun z => the_102 M τ z c) (hsupp : ∀ c, ∃ z, the_102 M τ z c ≠ 0)
    {z₀ : Fin g → ℂ} {h_arg_1796 : E →ₐ[base_field] ℂ} (h₀ : BoundedPowerSeriesSum τ x z₀ h_arg_1796)
    (huniq : ∀ (z : Fin g → ℂ) (ev : E →ₐ[base_field] ℂ), BoundedPowerSeriesSum τ x z ev → ∀ eval_sum_eq_zero_map, BoundedPowerSeriesSum τ x z eval_sum_eq_zero_map → eval_sum_eq_zero_map = ev)
    (hper : ∀ (z : Fin g → ℂ) (ev : E →ₐ[base_field] ℂ), BoundedPowerSeriesSum τ x z ev → ∀ w, BoundedPowerSeriesSum τ x w ev ↔ FlatGradedFrame τ M (z - w))
    (ht : ∀ (q : Fin g ⊕ Fin g → ℚ) (z : Fin g → ℂ) (ev : E →ₐ[base_field] ℂ), BoundedPowerSeriesSum τ x z ev →
      BoundedPowerSeriesSum τ x (z + eve_101 τ q) (ev.comp (t q : E →ₐ[base_field] E)))
    (hshift : theta_translation_law) : ∃ Θ : AdditiveFieldAction E (IterateUpperBound g M), ThetaTranslationLaw τ x Θ := by
  haveI : NeZero (M ^ 2) := ⟨pow_ne_zero 2 hM.ne'⟩
  have hM' : (M : ℚ) ≠ 0 := by exact_mod_cast hM.ne'
  have eva_108 := theta_normalization_criterion t hM hx hθ h_loc_17519 hcont hsupp ht h₀
  have hfix := bounded_series_translate t hM hτ hx hθ ht hper hshift h₀ eva_108
  have h_loc_10984 : (M : ℤ) ∣ ((M ^ 2 : ℕ) : ℤ) := ⟨M, by push_cast; ring⟩
  have hr : ∀ n : Fin g ⊕ Fin g → ℤ, tangent_minor_cross_identity hM x (fun j => (n j : ZMod (M ^ 2))) = x (characteristic_of_int_vector hM n) :=
    fun n => congrArg x (characteristic_eq_of_congruent hM fun j => h_loc_10984.trans (square_dvd_scaled_representative hM n j))
  have height_ratio_le : ∀ v : Fin g ⊕ Fin g → ℤ, (∀ e : Fin g ⊕ Fin g → ℤ,
      ∃ k : ℤ, conjugate_dual_list_criterion (fun j => (v j : ℚ) / M) (fun j => (e j : ℚ)) = k) → ∀ j, (M : ℤ) ∣ v j := by
    intro v wed_100 j
    obtain ⟨k, hk⟩ := integral_coordinates_of_integral_pairings _ wed_100 j
    rw [div_eq_iff hM'] at hk
    exact ⟨k, by rw [mul_comm]; exact_mod_cast hk⟩
  have hrep : ∀ a ∈ period_subgroup_locus g M, ∀ j, (M : ℤ) ∣ ideal_power_representative a j := fun a ha =>
    (mem_period_subgroup_iff_dvd hM _).1 (by rw [rounded_index_bound_of_not_mem hM a]; exact ha)
  refine ⟨⟨translate_residue_coordinates t, period_subgroup_locus g M, tangent_minor_cross_identity hM x, evaluation_translation_periodicity t hM ht hper huniq h₀, ?_, fun m => eva_108 _, ?_, ?_, ?_,
    ?_⟩, ⟨fun n z ev h => translation_periodicity_criterion t hM ht hper n h, ?_, ?_⟩⟩
  ·
    intro a ha
    have h1 := ht (fun j => (ideal_power_representative a j : ℚ) / M) z₀ h_arg_1796 h₀
    have e : h_arg_1796.comp (t (fun j => (ideal_power_representative a j : ℚ) / M) : E →ₐ[base_field] E) = h_arg_1796 := by
      ext y
      exact congrArg h_arg_1796 (ha y)
    rw [e] at h1
    obtain ⟨k, hk⟩ := (hper z₀ h_arg_1796 h₀ _).1 h1
    rw [sub_add_cancel_left, ← period_map_neg] at hk
    funext j
    have h2 := congrFun (hinj hk) j
    simp only [Pi.neg_apply] at h2
    have h3 : (ideal_power_representative a j : ℚ) = -((M : ℚ) * M) * k j := by
      have h4 := congrArg (· * (M : ℚ)) h2
      simp only [neg_mul, div_mul_cancel₀ _ hM'] at h4
      linear_combination -h4
    have h5 : ideal_power_representative a j = -((M : ℤ) * M) * k j := by exact_mod_cast h3
    show a j = 0
    rw [← cast_ideal_power_representative hM a j, h5, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact ⟨-k j, by push_cast; ring⟩
  ·
    intro m m'
    obtain ⟨q, ζ, hζ, local_valuation_transfer_of_variable_family, -⟩ :=
      bounded_series_sum_translate t hM hτ hx hθ ht hper hshift h₀ (ideal_power_representative m) (ideal_power_representative m')
    rw [rounded_index_bound_of_not_mem hM m'] at local_valuation_transfer_of_variable_family
    have prime_measure_eq_1 : ζ ≠ 0 := by
      rintro rfl
      rw [map_zero] at hζ
      exact Complex.exp_ne_zero _ hζ.symm
    refine ⟨ζ⁻¹, ?_⟩
    show x (characteristic_of_int_vector hM (ideal_power_representative (m + m'))) =
      ζ⁻¹ • (x (characteristic_of_int_vector hM (ideal_power_representative m')) * translate_residue_coordinates t m' (x (characteristic_of_int_vector hM (ideal_power_representative m))))
    rw [local_valuation_transfer_of_variable_family, Algebra.smul_def, ← mul_assoc, ← map_mul, inv_mul_cancel₀ prime_measure_eq_1, map_one, one_mul]
    exact congrArg x (characteristic_eq_of_congruent hM fun j => h_loc_10984.trans (dvd_representative_add_sub hM m m' j))
  ·
    intro l hl
    refine ⟨1, ?_⟩
    show algebraMap base_field E 1 = x (characteristic_of_int_vector hM (ideal_power_representative l))
    rw [characteristic_eq_standard_of_dvd hM (hrep l hl), hx, map_one]
  ·
    intro l hl h_arg_5088
    have hl₁ : ∀ j, ∃ c, ideal_power_representative l j = M * c := hrep l hl
    choose u hu using hl₁
    have hl' : (fun j => ((M * u j : ℤ) : ZMod (M ^ 2))) = l := by
      funext j
      rw [← hu j, cast_ideal_power_representative hM]
    have hu' : ∀ j, (M : ℤ) ∣ u j := height_ratio_le u fun e => by
      have h1 := h_arg_5088 (fun j => (e j : ZMod (M ^ 2)))
      rw [hr e, ← hl'] at h1
      obtain ⟨k, hk⟩ := (hfix e u).1 h1
      rw [scaled_dual_pairing_skew] at hk
      exact ⟨-k, by push_cast; linarith⟩
    rw [← hl']
    funext j
    obtain ⟨w, hw⟩ := hu' j
    show ((M * u j : ℤ) : ZMod (M ^ 2)) = 0
    rw [hw, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact ⟨w, by push_cast; ring⟩
  ·
    intro m hm
    rw [← rounded_index_bound_of_not_mem hM m]
    refine (mem_period_subgroup_iff_dvd hM _).2 (height_ratio_le _ fun e => (hfix (ideal_power_representative m) e).1 ?_)
    have h1 := hm _ ((mem_period_subgroup_iff_dvd hM (fun j => (M : ℤ) * e j)).2 fun j => dvd_mul_right _ _)
    exact h1
  ·
    intro z
    constructor
    · rintro ⟨m, rfl⟩
      refine ⟨fun j => M * m j, ?_, (mem_period_subgroup_iff_dvd hM _).2 fun j => dvd_mul_right _ _⟩
      congr 1
      funext j
      push_cast
      field_simp
    · rintro ⟨n, rfl, hn⟩
      have hn₁ : ∀ j, ∃ c, n j = M * c := (mem_period_subgroup_iff_dvd hM n).1 hn
      choose m hm using hn₁
      refine ⟨m, ?_⟩
      congr 1
      funext j
      rw [hm j]
      push_cast
      field_simp
  ·
    intro l n
    show translate_residue_coordinates t _ (tangent_minor_cross_identity hM x _) = tangent_minor_cross_identity hM x _ ↔ _
    rw [hr n, hfix n l, dual_pairing_skew]
    constructor
    · rintro ⟨k, hk⟩
      exact ⟨-k, by push_cast; linarith⟩
    · rintro ⟨k, hk⟩
      exact ⟨-k, by push_cast; linarith⟩

end Field

end ideal_norm_bound_3

open ideal_norm_bound_3 in
public theorem core_compatibility_12 : core_condition_phi := by
  intro h_loc_6248 h_loc_8050 h_subset_62 h_ne_zero_976 hTS
  unfold ideal_norm_bound_3 universal_rank_condition period_matrix_property
  intro inst g M hM τ hE hτ E _ _ x hx
  obtain ⟨hθ, -, -, h_loc_17519, hinj, h_loc_24996⟩ := h_loc_6248 g M hM τ hE hτ
  obtain ⟨-, hgen⟩ := h_loc_8050 g M hM τ hE hτ E x hx
  obtain ⟨z, ev, wed_100, -⟩ := (dense_of_mem_residual (hgen Unit)).nonempty
  have h_loc_17420 := h_subset_62 g M hM τ hE hτ E x hx
  choose t ht using h_ne_zero_976 g M hM τ hE hτ E x hx
  exact theta_support_of_dense_periods t hM hτ.1 hx.2.1 hθ hinj h_loc_17519 (fun c => (h_loc_24996 c).1.continuous) (fun c => (h_loc_24996 c).2)
    (wed_100 ()) (fun z ev h => (h_loc_17420 z ev h).1) (fun z ev h => (h_loc_17420 z ev h).2.2.1) ht hTS

end w_arith.AbelianHeights_1.Dual
