import P.PlaneInterpolationBound_M55342
import P.ExistsIntegralProjectiveFamily_M94629
import P.ExistsAuxiliaryOfOrbitApproximation_M86282
import P.NumberFieldChartEmbedding_M43867
import P.EquivariantPeriodAction_M79231
import P.FieldCoordinateRelationsOfComputable_M15991
import P.ProductGeodesicApply_M48451

namespace NumberFieldEmbeddings_1

open Eff_100 ComplexArithmetic.K Height Module

def field_count_bound (b k : ℕ) : ℕ := 16 * k * polynomial_level_bound b (16 * k) * k

def finite_height_bound (b n k B : ℕ) : ℕ :=
  (((16 * k) ^ (2 * b) * B + 1) ^ polynomial_level_bound b (16 * k)) ^ 2 *
    (submodule_bound_of_finite_ring_bounds B (polynomial_level_bound b (16 * k) * submodule_bound_of_finite_ring_bounds B B) + 1) * n +
      (16 * k) ^ (2 * b) * B + polynomial_level_bound b (16 * k) + submodule_bound_of_finite_ring_bounds B B * n + n

theorem polynomial_level_bound_mono {g b N : ℕ} (N₀ : N ≠ 0) (h : g ≤ b) : polynomial_level_bound g N ≤ polynomial_level_bound b N :=
  Nat.mul_le_mul (by omega) ((Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (by omega)) _).trans
    (Nat.pow_le_pow_right (by positivity) h))

variable {K : Equ_100} [NumberField K]

theorem mem_embedding_range_of_fixed (e : Alg_100 →+* ℂ) {z : ℂ} (hz : IsAlgebraic ℚ z)
    (h : ∀ σ : Eff_100.bou_100 (e '' K), σ.1 z = z) : z ∈ (e.comp (algebraMap K Alg_100)).range := by
  obtain ⟨w, rfl⟩ := exists_preimage_of_algebraic_1 e hz
  refine ⟨⟨w, PairedCoreHypotheses.mem_range_of_fixed_by_aut_1 fun γ => ?_⟩, rfl⟩
  obtain ⟨σ, hσ⟩ := DualLieFrames.T.specialization_comparison e γ.1
  exact e.injective ((hσ w).symm.trans (h ⟨σ, by
    rintro _ ⟨x, hx, rfl⟩
    rw [hσ, γ.2 x hx]⟩))

theorem algebraic_element_mem_bounded_list (i : K →+* ℂ) {H : ℕ} (hK : finrank ℚ K ≤ H) {x : K} (hx : logHeight₁ x ≤ H) :
    bounded_integer_relations (3 ^ H) (integer_tuple_list ((3 ^ H * 3 ^ H) ^ 3 ^ H * 2 ^ 3 ^ H * (3 ^ H) ^ 3 ^ H) (3 ^ H + 1)) x := by
  have h3 : H ≤ 3 ^ H := (Nat.lt_pow_self (by norm_num)).le
  obtain ⟨l, hl, l₀, e⟩ := exists_bounded_integer_relation_1 i (x := x) (hK.trans h3) (by
    rw [mulHeight₁_eq_mulHeight]
    exact mul_height_le_of_log_height_le_1 (logHeight₁_eq_logHeight x ▸ hx))
  refine ⟨hx.trans (Nat.cast_le.2 h3), l, hl, l₀, i.injective (((map_zero i).trans e.symm).trans ?_).symm⟩
  clear hl l₀ e
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

theorem Com_100.Isc_100.period_bound_of_frames (frames : complex_uniformization_condition) (linear : arithmetic_geometry_condition) {A : Abe_100 K} {e : Alg_100 →+* ℂ}
    {g k b n B : ℕ} {F : Com_100 A e g} {X : SeparatingFormFamily g k _ _} (cover : F.Isc_100 X) (hg : g ≤ b)
    (hK : finrank ℚ K ≤ n) {c ω : ℂ} (c₀ : c ≠ 0) (h : X.finite_lattice_configuration (field_count_bound g k) B ω)
    (low : ∀ b, X.AlgebraicTorsionValues (field_count_bound g k) B (c • X.base_estimate_of_norm_transform b) ∧ ∀ σ : RingAut ℂ, σ ω = ω →
      ∀ x, X.map (field_count_bound g k • x) = 0 → σ (c * X.base_estimate_of_norm_transform b x) = c * X.base_estimate_of_norm_transform b x) :
    abelian_variety_height_condition_2 (finite_height_bound b n k B) (logHeight₁ · ≤ finite_height_bound b n k B) A := by
  have k₀ := X.ne_zero
  have M₀ : field_count_bound g k ≠ 0 := by
    unfold field_count_bound polynomial_level_bound
    positivity
  obtain ⟨m, hm, ψ, s, hψ⟩ := SeparatingFormFamily.norm_transform_of_stabilizer_fixed M₀ (Nat.mul_dvd_mul_right (dvd_mul_right _ _) k) h c₀
    (fun b => (low b).1) fun b σ => (low b).2 σ.1
  obtain ⟨f, Λ, model⟩ := s.exists_integral_projective_family
  obtain ⟨A', ch, iso, origin, points⟩ := exists_local_uniform_crt frames linear cover s model fun i => (hψ i).is_algebraic_of_is_integral_adjoin
  have zero : X.map (field_count_bound g k • 0) = 0 := by simp
  choose o ho using fun i => mem_embedding_range_of_fixed (K := K) e ((hψ i).low 0 zero).is_algebraic_of_null_ratios fun σ => by
    simpa using s.form_transform_self σ i 1 0 0 one_ne_zero (by simp) (by simp)
  replace hm : m ≤ (16 * k) ^ (2 * b) * B :=
    hm.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega)))
  have hr := polynomial_level_bound_mono (N := 16 * k) (by omega) hg
  have value (v : (Fin (polynomial_level_bound g (16 * k)) → Fin m) → K) (y : Fin m → Alg_100) :
      e (∑ μ, (v μ : Alg_100) * ∏ j, y (μ j)) = ∑ μ, e.comp (algebraMap K Alg_100) (v μ) * ∏ j, (e ∘ y) (μ j) := by simp
  refine abelian_variety_height_condition_2.the_101 ⟨m, by unfold finite_height_bound; omega, polynomial_level_bound g (16 * k),
    by unfold finite_height_bound; omega, ch, o, {v | (∀ x, ∑ μ, e.comp (algebraMap K Alg_100) (v μ) * ∏ j, ψ (μ j) x = 0) ∧
      ∀ μ, logHeight₁ (v μ) ≤ finite_height_bound b n k B}, origin _ (funext ho), fun i => ?_, fun _ wed_100 => wed_100.2,
    fun y => (points y).trans (and_congr_right fun y₀ => ⟨?_, fun hy => by_contra fun off => ?_⟩)⟩ iso
  · refine (ArithmeticComplexityBounds.log_height_ratio_le_1 (ho i ▸ (hψ i).low 0 zero)).trans ?_
    have := Nat.mul_le_mul_left (submodule_bound_of_finite_ring_bounds B B) hK
    rw [← Nat.cast_mul, Nat.cast_le, finite_height_bound]
    omega
  · rintro ⟨z, a, hz⟩ v wed_100
    obtain ⟨P, hP⟩ := X.exi_130.exists_continuous_linear_equiv_uniformization
    obtain ⟨x, rfl⟩ := P.surjective z
    obtain ⟨d, -, hd⟩ := model.value x
    rw [hP, hd, smul_smul] at hz
    generalize a * d = t at hz
    refine e.injective ((value v y).trans ?_)
    simp only [hz, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, mul_left_comm _ (∏ _j, t), map_zero,
      ← Finset.mul_sum, wed_100.1, mul_zero]
  · obtain ⟨Q, hQ, Q₀, Q₁⟩ := model.exists_auxiliary_of_orbit_approximation s (y := e ∘ y)
      (fun h0 => y₀ (funext fun i => e.injective ((congrFun h0 i).trans (map_zero e).symm))) fun z a hz => off ⟨z, a, hz⟩
    obtain ⟨v, v₀, v₁, wed_100⟩ := s.number_field_chart_embedding M₀ dvd_rfl h hψ (e.comp (algebraMap K Alg_100))
      (fun _ => mem_embedding_range_of_fixed e) hQ Q₀ Q₁
    refine v₁ ((value v y).symm.trans ((map_eq_zero e).2 (hy v ⟨v₀, fun μ => (wed_100 μ).trans (Nat.cast_le.2 ?_)⟩)))
    rw [Fintype.card_fin, finite_height_bound, add_assoc, add_assoc, add_assoc]
    refine le_trans (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left ?_ 2) ?_) hK) le_self_add
    · exact (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (Nat.succ_pos _) hr)
    · unfold submodule_bound_of_finite_ring_bounds
      gcongr

attribute [local irreducible] Computable in
theorem computable_finite_height_bound {b k B : ℕ → ℕ} (hb : Computable b) (hk : Computable k) (hB : Computable B) :
    Computable fun n => finite_height_bound (b n) n (k n) (B n) := by
  obtain ⟨r, hr, e⟩ : ∃ r : ℕ → ℕ, Computable r ∧ ∀ n, r n = polynomial_level_bound (b n) (16 * k n) :=
    ⟨_, by unfold polynomial_level_bound; fun_prop, fun _ => rfl⟩
  obtain ⟨t, ht, e'⟩ : ∃ t : ℕ → ℕ, Computable t ∧ ∀ n, t n = submodule_bound_of_finite_ring_bounds (B n) (B n) :=
    ⟨_, by unfold submodule_bound_of_finite_ring_bounds; fun_prop, fun _ => rfl⟩
  simp only [finite_height_bound, ← e, ← e']
  unfold submodule_bound_of_finite_ring_bounds
  fun_prop

attribute [local irreducible] Computable in
theorem number_field_bound_of_level_constants {β : ℕ → ℕ} (hβ : Computable β) (frames : complex_uniformization_condition) (linear : arithmetic_geometry_condition)
    (covers : field_coordinate_relations β) (exists_uniform_level_constants : computable_algebraic_torsion_value_bound β) : arithmetic_scheme_bound β := by
  obtain ⟨k, hk, covers⟩ := covers
  obtain ⟨B, hB, exists_uniform_level_constants⟩ := exists_uniform_level_constants
  have h₁ : Computable fun n => field_count_bound (β n) (k n).factorial := by
    unfold field_count_bound polynomial_level_bound
    fun_prop
  have h₂ : Computable fun n => B n (field_count_bound (β n) (k n).factorial) := hB.comp .id h₁
  obtain ⟨H, hH, eq⟩ : ∃ H : ℕ → ℕ, Computable H ∧
      ∀ n, H n = finite_height_bound (β n) n (k n).factorial (B n (field_count_bound (β n) (k n).factorial)) :=
    ⟨_, computable_finite_height_bound hβ (by fun_prop) h₂, fun _ => rfl⟩
  have h₃ : Computable fun n => 3 ^ H n := by fun_prop
  refine ⟨_, _, h₃, computable_integer_tuple_list.comp h₃, fun n K _ A d₁ d₂ hK good => ?_⟩
  have := AlgebraicClosure.isAlgebraic ℚ
  let e : Alg_100 →+* ℂ := (IsAlgClosed.lift : Alg_100 →ₐ[ℚ] ℂ)
  obtain ⟨F⟩ := ((frames K).2 A e).1
  obtain ⟨X, cover⟩ := covers n K A e _ F d₁ d₂ hK good
  have k₀ := X.ne_zero
  obtain ⟨c, ω, c₀, h, low⟩ := exists_uniform_level_constants n (field_count_bound (β n) (k n).factorial) K A e _ F d₁ d₂ hK good _
    (field_count_bound (dim A) (k n).factorial) X (by unfold field_count_bound polynomial_level_bound; positivity)
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (polynomial_level_bound_mono (by omega) d₂)))
    ((dvd_mul_right _ _).mul_right _) cover
  have h3 : H n ≤ 3 ^ H n := (Nat.lt_pow_self (by norm_num)).le
  have presentation_polynomials {x : K} := algebraic_element_mem_bounded_list (H := H n) (x := x) (e.comp (algebraMap K Alg_100))
    (hK.1.trans (eq n ▸ Nat.le_add_left _ _))
  obtain ⟨m, hm, d, hd, ch, o, S, s₁, s₂, s₃, s₄⟩ := eq n ▸ cover.period_bound_of_frames frames linear d₂ hK.1 c₀ h low
  exact ⟨m, hm.trans h3, d, hd.trans h3, ch, o, S, s₁, fun i => presentation_polynomials (s₂ i), fun Q hQ μ => presentation_polynomials (s₃ Q hQ μ), s₄⟩

end NumberFieldEmbeddings_1
