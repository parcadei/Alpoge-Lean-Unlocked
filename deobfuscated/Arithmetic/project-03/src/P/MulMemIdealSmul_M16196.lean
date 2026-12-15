module
public import P.NormalizedAevalMemChart_M58367
public import P.ExistsPowControlOfInjective_M86014

@[expose] public section

noncomputable section

namespace w_arith.number_field_valuation_condition_1

open MvPolynomial

variable {B K ι ν : Type} [CommRing B] [Field K] [Algebra B K] {g : ℕ}

theorem exists_idempotent_mod_pow_lift {A : Type*} [CommRing A] [Algebra B A] (I : Ideal B) (n : ℕ) (x : A)
    (hx : x * x - x ∈ I.map (algebraMap B A)) :
    ∃ x' : A, x' - x ∈ I.map (algebraMap B A) ∧ x' * x' - x' ∈ (I ^ n).map (algebraMap B A) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨x, by simp, ?_⟩
    rw [pow_zero, Ideal.one_eq_top, Ideal.map_top]
    exact Submodule.mem_top
  have hle : (I ^ n).map (algebraMap B A) ≤ I.map (algebraMap B A) :=
    Ideal.map_mono (Ideal.pow_le_self hn.ne')
  have exists_det_difference_representation : ∀ z ∈ RingHom.ker (Ideal.Quotient.factor hle), IsNilpotent z := by
    intro z hz
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
    rw [RingHom.mem_ker, Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem] at hz
    refine ⟨n, ?_⟩
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, Ideal.map_pow]
    exact Ideal.pow_mem_pow hz n
  obtain ⟨e', lie_bracket_eq_zero_of_ne, h_loc_7854⟩ := exists_isIdempotentElem_eq_of_ker_isNilpotent _ exists_det_difference_representation
    (Ideal.Quotient.mk (I.map (algebraMap B A)) x) ⟨Ideal.Quotient.mk _ x, Ideal.Quotient.factor_mk _ _⟩
    (by rw [IsIdempotentElem, ← map_mul, Ideal.Quotient.eq]; exact hx)
  obtain ⟨x', rfl⟩ := Ideal.Quotient.mk_surjective e'
  refine ⟨x', ?_, ?_⟩
  · rwa [Ideal.Quotient.factor_mk, Ideal.Quotient.eq] at h_loc_7854
  · rwa [IsIdempotentElem, ← map_mul, Ideal.Quotient.eq] at lie_bracket_eq_zero_of_ne

theorem idempotent_congruent_mod_pow {A : Type*} [CommRing A] [Algebra B A] (I : Ideal B) (n : ℕ) {x x' : A}
    (hx : x * x - x ∈ (I ^ n).map (algebraMap B A)) (hx' : x' * x' - x' ∈ (I ^ n).map (algebraMap B A))
    (h : x - x' ∈ I.map (algebraMap B A)) : x - x' ∈ (I ^ n).map (algebraMap B A) := by
  rw [← Ideal.Quotient.eq]
  refine eq_of_isNilpotent_sub_of_isIdempotentElem ?_ ?_ ⟨n, ?_⟩
  · rw [IsIdempotentElem, ← map_mul, Ideal.Quotient.eq]; exact hx
  · rw [IsIdempotentElem, ← map_mul, Ideal.Quotient.eq]; exact hx'
  · rw [← map_sub, ← map_pow, Ideal.Quotient.eq_zero_iff_mem, Ideal.map_pow]
    exact Ideal.pow_mem_pow h n

theorem exists_parameter_chart_comparison {y : ι → K} (𝔪 : Ideal B) (n : ℕ) (e : ι → K) (he : ∀ c, e c ∈ exists_chart_for_parameter_fiber B y c)
    (hi : ∀ c, e c * e c - e c ∈ 𝔪 • (exists_chart_for_parameter_fiber B y c).toSubmodule)
    (hc : ∀ c c', e c - e c' ∈ 𝔪 • (exists_chart_for_parameter_fiber B y c ⊔ exists_chart_for_parameter_fiber B y c').toSubmodule) :
    ∃ e' : ι → K, (∀ c, e' c ∈ exists_chart_for_parameter_fiber B y c) ∧ (∀ c, e' c - e c ∈ 𝔪 • (exists_chart_for_parameter_fiber B y c).toSubmodule) ∧
      (∀ c, e' c * e' c - e' c ∈ 𝔪 ^ n • (exists_chart_for_parameter_fiber B y c).toSubmodule) ∧
      ∀ c c', e' c - e' c' ∈ 𝔪 ^ n • (exists_chart_for_parameter_fiber B y c ⊔ exists_chart_for_parameter_fiber B y c').toSubmodule := by
  have key : ∀ c, ∃ x : exists_chart_for_parameter_fiber B y c, ((x : K) - e c ∈ 𝔪 • (exists_chart_for_parameter_fiber B y c).toSubmodule) ∧
      (x : K) * x - x ∈ 𝔪 ^ n • (exists_chart_for_parameter_fiber B y c).toSubmodule := by
    intro c
    obtain ⟨x, h1, h2⟩ := exists_idempotent_mod_pow_lift 𝔪 n (⟨e c, he c⟩ : exists_chart_for_parameter_fiber B y c)
      ((mem_smul_submodule_iff_mem_map _ _ _).mp (hi c))
    exact ⟨x, (mem_smul_submodule_iff_mem_map _ _ (x - ⟨e c, he c⟩)).mpr h1,
      (mem_smul_submodule_iff_mem_map _ _ (x * x - x)).mpr h2⟩
  choose x hx1 hx2 using key
  refine ⟨fun c => x c, fun c => (x c).2, hx1, hx2, fun c c' => ?_⟩
  have mono : ∀ (I : Ideal B) {D D' : Subalgebra B K}, D ≤ D' →
      I • D.toSubmodule ≤ I • D'.toSubmodule := fun I _ _ h => Submodule.smul_mono le_rfl fun _ hz => h hz
  have hl : exists_chart_for_parameter_fiber B y c ≤ exists_chart_for_parameter_fiber B y c ⊔ exists_chart_for_parameter_fiber B y c' := le_sup_left
  have hr : exists_chart_for_parameter_fiber B y c' ≤ exists_chart_for_parameter_fiber B y c ⊔ exists_chart_for_parameter_fiber B y c' := le_sup_right
  let u : ↥(exists_chart_for_parameter_fiber B y c ⊔ exists_chart_for_parameter_fiber B y c') := ⟨x c, hl (x c).2⟩
  let u' : ↥(exists_chart_for_parameter_fiber B y c ⊔ exists_chart_for_parameter_fiber B y c') := ⟨x c', hr (x c').2⟩
  have h3 : (x c : K) - x c' = ((x c : K) - e c) - ((x c' : K) - e c') + (e c - e c') := by ring
  have h4 : (u : K) - u' ∈ 𝔪 • (exists_chart_for_parameter_fiber B y c ⊔ exists_chart_for_parameter_fiber B y c').toSubmodule := by
    show (x c : K) - x c' ∈ _
    rw [h3]
    exact add_mem (sub_mem (mono _ hl (hx1 c)) (mono _ hr (hx1 c'))) (hc c c')
  exact (mem_smul_submodule_iff_mem_map _ _ (u - u')).mpr (idempotent_congruent_mod_pow 𝔪 n
    ((mem_smul_submodule_iff_mem_map _ _ (u * u - u)).mp (mono _ hl (hx2 c)))
    ((mem_smul_submodule_iff_mem_map _ _ (u' * u' - u')).mp (mono _ hr (hx2 c')))
    ((mem_smul_submodule_iff_mem_map _ _ (u - u')).mp h4))

theorem cutoff_mem_adjoin {y : ι → K} {m : ℕ} {s : K} (hs : s ∈ local_sq_error_cutoff_estimate B y m) :
    s ∈ Algebra.adjoin B (Set.range y) := by
  obtain ⟨G, -, rfl⟩ := cutoff_iff_coeff_degree.mp hs
  rw [Algebra.adjoin_range_eq_range_aeval]
  exact ⟨G, rfl⟩

theorem cutoff_div_pow_mem_ideal_smul {y : ι → K} {m : ℕ} (I : Ideal B) {s : K} (hs : s ∈ I • local_sq_error_cutoff_estimate B y m) (c : ι) :
    s / y c ^ m ∈ I • (exists_chart_for_parameter_fiber B y c).toSubmodule := by
  refine Submodule.smul_induction_on hs (fun r hr t ht => ?_) (fun a b ha hb => ?_)
  · rw [smul_div_assoc]
    exact Submodule.smul_mem_smul hr (normalized_aeval_mem_chart_1 ht c)
  · rw [add_div]
    exact add_mem ha hb

theorem mul_mem_ideal_smul (A : Subalgebra B K) (I : Ideal B) {t x : K} (ht : t ∈ A)
    (hx : x ∈ I • A.toSubmodule) : t * x ∈ I • A.toSubmodule := by
  have hxA : x ∈ A := Submodule.smul_le_right hx
  exact (mem_smul_submodule_iff_mem_map A I (⟨t, ht⟩ * ⟨x, hxA⟩)).mpr
    (Ideal.mul_mem_left _ _ ((mem_smul_submodule_iff_mem_map A I ⟨x, hxA⟩).mp hx))

theorem map_mem_extended_ideal {A L : Type*} [CommRing A] [CommRing L] [Algebra B A] [Algebra B L]
    (φ : A →ₐ[B] L) (I : Ideal B) {x : A} (hx : x ∈ I.map (algebraMap B A)) :
    φ x ∈ I.map (algebraMap B L) := by
  have := Ideal.mem_map_of_mem (φ : A →+* L) hx
  rwa [Ideal.map_map, AlgHom.comp_algebraMap] at this

theorem eq_zero_of_mem_map_of_annihilated {A : Type*} [CommRing A] [Algebra B A] {I : Ideal B}
    (hI : ∀ r ∈ I, algebraMap B A r = 0) {z : A} (hz : z ∈ I.map (algebraMap B A)) : z = 0 := by
  have hle : I.map (algebraMap B A) ≤ ⊥ := Ideal.map_le_iff_le_comap.mpr fun r hr => by
    rw [Ideal.mem_comap, Ideal.mem_bot]
    exact hI r hr
  exact Ideal.mem_bot.mp (hle hz)

theorem parameter_chart_residue_map [IsNoetherianRing B] [Finite ι] {y : ι → K} (hy : ∀ a, y a ≠ 0) (𝔪 : Ideal B)
    [𝔪.IsMaximal] {m : ℕ} (hs : ∀ n, vanishing_to_order B y (𝔪 ^ n) m)
    (s : Algebra.adjoin B (Set.range y) →ₐ[B] B) (c₀ : ι) (ψ : exists_chart_for_parameter_fiber B y c₀ →ₐ[B] B ⧸ 𝔪)
    (h₀ : s ⟨y c₀, Algebra.subset_adjoin ⟨c₀, rfl⟩⟩ ∉ 𝔪)
    (hψ : ∀ a, ψ ⟨y a / y c₀, div_coordinate_mem_chart_1 y a c₀⟩ * Ideal.Quotient.mk 𝔪 (s ⟨y c₀, Algebra.subset_adjoin ⟨c₀, rfl⟩⟩) =
      Ideal.Quotient.mk 𝔪 (s ⟨y a, Algebra.subset_adjoin ⟨a, rfl⟩⟩))
    (e : ι → K) (he : ∀ c, e c ∈ exists_chart_for_parameter_fiber B y c) (hi : ∀ c, e c * e c - e c ∈ 𝔪 • (exists_chart_for_parameter_fiber B y c).toSubmodule)
    (hc : ∀ c c', e c - e c' ∈ 𝔪 • (exists_chart_for_parameter_fiber B y c ⊔ exists_chart_for_parameter_fiber B y c').toSubmodule) (he₀ : ψ ⟨e c₀, he c₀⟩ = 0) (c : ι) :
    e c ∈ 𝔪 • (exists_chart_for_parameter_fiber B y c).toSubmodule := by
  classical
  let weighted_polynomial_submodule_of_lattice_pairs := Algebra.adjoin B (Set.range y)
  have : Nontrivial B := (Ideal.Quotient.mk 𝔪).domain_nontrivial
  have : Algebra.FiniteType B weighted_polynomial_submodule_of_lattice_pairs :=
    (Subalgebra.fg_iff_finiteType _).mp ⟨(Set.finite_range y).toFinset, by rw [Set.Finite.coe_toFinset]⟩
  have : IsNoetherianRing weighted_polynomial_submodule_of_lattice_pairs := Algebra.FiniteType.isNoetherianRing B weighted_polynomial_submodule_of_lattice_pairs
  let G : Submodule B weighted_polynomial_submodule_of_lattice_pairs := (local_sq_error_cutoff_estimate B y m).comap weighted_polynomial_submodule_of_lattice_pairs.val.toLinearMap
  have h_loc_7814 : G.map weighted_polynomial_submodule_of_lattice_pairs.val.toLinearMap = local_sq_error_cutoff_estimate B y m :=
    le_antisymm (Submodule.map_comap_le _ _) fun t ht => ⟨⟨t, cutoff_mem_adjoin ht⟩, ht, rfl⟩
  have h_loc_18764 : G.FG := Submodule.fg_of_fg_map_injective weighted_polynomial_submodule_of_lattice_pairs.val.toLinearMap Subtype.val_injective
    (h_loc_7814 ▸ fg_local_cutoff_ideal y m)
  obtain ⟨ν, Q, h_loc_3705, h_le_3344, h_loc_21546⟩ := w_arith.AnalyticHypotheses.exists_ideal_between_kernel_powers s G h_loc_18764
  have : Module.Finite B (weighted_polynomial_submodule_of_lattice_pairs ⧸ Q) := w_arith.AnalyticHypotheses.finite_quotient_of_ker_pow_le s h_loc_3705
  let φ : G →ₗ[B] weighted_polynomial_submodule_of_lattice_pairs ⧸ Q := (Ideal.Quotient.mkₐ B Q).toLinearMap ∘ₗ G.subtype
  have hφ : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    exact Subtype.ext (h_loc_21546 _ x.2 (Ideal.Quotient.eq_zero_iff_mem.mp hx))
  obtain ⟨n₀, hn₀⟩ := w_arith.AnalyticHypotheses.exists_pow_control_of_injective φ hφ 𝔪
  obtain ⟨n, hn⟩ : ∃ n, n = n₀ + 1 := ⟨_, rfl⟩
  have hn1 : n ≠ 0 := by omega
  obtain ⟨e', h_le_734, h_arg_11524, h_loc_24403, h_le_2790⟩ := exists_parameter_chart_comparison 𝔪 n e he hi hc
  obtain ⟨b, hb, hbt⟩ := hs n (fun c' => e' c' * (y c / y c') ^ m)
    (fun c' => Subalgebra.mul_mem _ (h_le_734 c') (Subalgebra.pow_mem _ (div_coordinate_mem_chart_1 y c c') m))
    (fun c₁ c₂ => by
      have h1 := hy c₁
      have h2 := hy c₂
      have hk : (y c₂ / y c₁) ^ m * (y c / y c₂) ^ m = (y c / y c₁) ^ m := by
        rw [← mul_pow]
        congr 1
        field_simp
      have heq : e' c₁ * (y c / y c₁) ^ m - (y c₂ / y c₁) ^ m * (e' c₂ * (y c / y c₂) ^ m) =
          (y c / y c₁) ^ m * (e' c₁ - e' c₂) := by
        linear_combination (-e' c₂) * hk
      rw [heq]
      exact mul_mem_ideal_smul _ _
        ((le_sup_left : exists_chart_for_parameter_fiber B y c₁ ≤ _) (Subalgebra.pow_mem _ (div_coordinate_mem_chart_1 y c c₁) m)) (h_le_2790 c₁ c₂))
  let grid_data_condition : Ideal weighted_polynomial_submodule_of_lattice_pairs := Q ⊔ (𝔪 ^ n).map (algebraMap B weighted_polynomial_submodule_of_lattice_pairs)
  have h_mem_939 : ∀ a ∈ grid_data_condition, ((Ideal.Quotient.mkₐ B 𝔪).comp s) a = 0 := by
    intro a ha
    obtain ⟨q, hq, x, hx, rfl⟩ := Submodule.mem_sup.mp ha
    have hsx : s x ∈ 𝔪 := by
      have := map_mem_extended_ideal s (𝔪 ^ n) hx
      rw [Algebra.algebraMap_self, Ideal.map_id] at this
      exact Ideal.pow_le_self hn1 this
    rw [AlgHom.comp_apply, map_add, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.add_mem _ (by rw [RingHom.mem_ker.mp (h_le_3344 hq)]; exact Ideal.zero_mem _) hsx
  let σ : weighted_polynomial_submodule_of_lattice_pairs ⧸ grid_data_condition →ₐ[B] B ⧸ 𝔪 := Ideal.Quotient.liftₐ grid_data_condition ((Ideal.Quotient.mkₐ B 𝔪).comp s) h_mem_939
  have hσ : ∀ a, σ (Ideal.Quotient.mk grid_data_condition a) = Ideal.Quotient.mk 𝔪 (s a) := fun a => rfl
  have hnil : ∀ z, σ z = 0 → IsNilpotent z := by
    intro z hz
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
    rw [hσ, Ideal.Quotient.eq_zero_iff_mem] at hz
    have ha : a ∈ RingHom.ker s ⊔ 𝔪.map (algebraMap B weighted_polynomial_submodule_of_lattice_pairs) := by
      have : a = (a - algebraMap B weighted_polynomial_submodule_of_lattice_pairs (s a)) + algebraMap B weighted_polynomial_submodule_of_lattice_pairs (s a) := by ring
      rw [this]
      refine Submodule.add_mem_sup ?_ (Ideal.mem_map_of_mem _ hz)
      rw [RingHom.mem_ker, map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self]
    refine ⟨ν + n, ?_⟩
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    refine (sup_le_sup h_loc_3705 (Ideal.map_pow _ _ _).ge) (Ideal.sup_pow_add_le_pow_sup_pow (Ideal.pow_mem_pow ha _))
  have h_lt_325 : ∀ z ∈ (𝔪 ^ n).map (algebraMap B (weighted_polynomial_submodule_of_lattice_pairs ⧸ grid_data_condition)), z = 0 := fun z hz =>
    eq_zero_of_mem_map_of_annihilated (fun r hr => by
      rw [← Ideal.Quotient.mk_algebraMap, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_sup_right (Ideal.mem_map_of_mem _ hr)) hz
  let y₀ : weighted_polynomial_submodule_of_lattice_pairs := ⟨y c₀, Algebra.subset_adjoin ⟨c₀, rfl⟩⟩
  have h_loc_22035 : IsUnit (weighted_polynomial_submodule_of_lattice_pairs.val y₀) := (hy c₀).isUnit
  have eva_108 : Ideal.Quotient.mk 𝔪 (s y₀) ≠ 0 := fun h => h₀ (Ideal.Quotient.eq_zero_iff_mem.mp h)
  have h_loc_1665 : IsUnit (Ideal.Quotient.mkₐ B grid_data_condition y₀) := by
    obtain ⟨v, wed_100⟩ := Ideal.Quotient.exists_inv eva_108
    obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective v
    have h1 : IsNilpotent (1 - Ideal.Quotient.mk grid_data_condition y₀ * algebraMap B (weighted_polynomial_submodule_of_lattice_pairs ⧸ grid_data_condition) w) := by
      refine hnil _ ?_
      rw [map_sub, map_one, map_mul, hσ, AlgHom.commutes, Ideal.Quotient.algebraMap_eq, wed_100, sub_self]
    have h2 : IsUnit (Ideal.Quotient.mk grid_data_condition y₀ * algebraMap B (weighted_polynomial_submodule_of_lattice_pairs ⧸ grid_data_condition) w) := by
      have := h1.isUnit_sub_one.neg
      rwa [neg_sub, sub_sub_cancel] at this
    exact isUnit_of_mul_isUnit_left h2
  let S := Localization.Away y₀
  let complex_function_space : S →ₐ[B] K := IsLocalization.Away.liftAlgHom y₀ h_loc_22035
  have h_loc_22177 : ∀ a : weighted_polynomial_submodule_of_lattice_pairs, complex_function_space (algebraMap weighted_polynomial_submodule_of_lattice_pairs S a) = a := fun a => IsLocalization.Away.lift_eq y₀ h_loc_22035 a
  have hfK : Function.Injective complex_function_space := by
    refine (IsLocalization.injective_iff_map_algebraMap_eq (Submonoid.powers y₀) (complex_function_space : S →+* K)).mpr
      fun a a' => ⟨fun h => by rw [h], fun h => ?_⟩
    change complex_function_space (algebraMap weighted_polynomial_submodule_of_lattice_pairs S a) = complex_function_space (algebraMap weighted_polynomial_submodule_of_lattice_pairs S a') at h
    rw [h_loc_22177, h_loc_22177] at h
    rw [Subtype.ext h]
  have h_loc_22468 : complex_function_space (IsLocalization.Away.invSelf y₀) = (y c₀)⁻¹ := by
    have := congrArg complex_function_space (IsLocalization.Away.mul_invSelf (S := S) y₀)
    rw [map_mul, map_one, h_loc_22177] at this
    exact eq_inv_of_mul_eq_one_right this
  have hle : exists_chart_for_parameter_fiber B y c₀ ≤ complex_function_space.range := Algebra.adjoin_le (by
    rintro _ ⟨a, rfl⟩
    refine ⟨algebraMap weighted_polynomial_submodule_of_lattice_pairs S ⟨y a, Algebra.subset_adjoin ⟨a, rfl⟩⟩ * IsLocalization.Away.invSelf y₀, ?_⟩
    change complex_function_space (algebraMap weighted_polynomial_submodule_of_lattice_pairs S ⟨y a, Algebra.subset_adjoin ⟨a, rfl⟩⟩ * IsLocalization.Away.invSelf y₀) =
      y a / y c₀
    rw [map_mul, h_loc_22177, h_loc_22468, div_eq_mul_inv])
  let h_loc_16305 : S →ₐ[B] weighted_polynomial_submodule_of_lattice_pairs ⧸ grid_data_condition := IsLocalization.Away.liftAlgHom y₀ h_loc_1665
  have h_loc_19287 : ∀ a : weighted_polynomial_submodule_of_lattice_pairs, h_loc_16305 (algebraMap weighted_polynomial_submodule_of_lattice_pairs S a) = Ideal.Quotient.mk grid_data_condition a := fun a =>
    IsLocalization.Away.lift_eq y₀ h_loc_1665 a
  let ρ : exists_chart_for_parameter_fiber B y c₀ →ₐ[B] weighted_polynomial_submodule_of_lattice_pairs ⧸ grid_data_condition :=
    h_loc_16305.comp ((AlgEquiv.ofInjective complex_function_space hfK).symm.toAlgHom.comp (Subalgebra.inclusion hle))
  have hρ : ∀ (t : exists_chart_for_parameter_fiber B y c₀) (a : weighted_polynomial_submodule_of_lattice_pairs) (k : ℕ), (t : K) * y c₀ ^ k = a →
      ρ t * Ideal.Quotient.mk grid_data_condition y₀ ^ k = Ideal.Quotient.mk grid_data_condition a := by
    intro t a k h
    have hfz : complex_function_space ((AlgEquiv.ofInjective complex_function_space hfK).symm (Subalgebra.inclusion hle t)) = t := by
      have := congrArg Subtype.val
        ((AlgEquiv.ofInjective complex_function_space hfK).apply_symm_apply (Subalgebra.inclusion hle t))
      rwa [AlgEquiv.ofInjective_apply] at this
    have h2 : (AlgEquiv.ofInjective complex_function_space hfK).symm (Subalgebra.inclusion hle t) * algebraMap weighted_polynomial_submodule_of_lattice_pairs S y₀ ^ k =
        algebraMap weighted_polynomial_submodule_of_lattice_pairs S a := hfK (by rw [map_mul, map_pow, h_loc_22177, h_loc_22177, hfz]; exact h)
    have h3 := congrArg h_loc_16305 h2
    rw [map_mul, map_pow, h_loc_19287, h_loc_19287] at h3
    exact h3
  have hP2 : ∀ t : exists_chart_for_parameter_fiber B y c₀, σ (ρ t) = ψ t := by
    rintro ⟨t, ht⟩
    induction ht using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨a, rfl⟩ := hx
      have h1 := hρ ⟨y a / y c₀, div_coordinate_mem_chart_1 y a c₀⟩ ⟨y a, Algebra.subset_adjoin ⟨a, rfl⟩⟩ 1
        (by rw [pow_one]; exact div_mul_cancel₀ _ (hy c₀))
      have h2 := congrArg σ h1
      rw [map_mul, map_pow, pow_one, hσ, hσ] at h2
      exact mul_right_cancel₀ eva_108 (h2.trans (hψ a).symm)
    | algebraMap r =>
      show σ (ρ (algebraMap B _ r)) = ψ (algebraMap B _ r)
      rw [AlgHom.commutes, AlgHom.commutes, AlgHom.commutes]
    | add x x' hx hx' ihx h_arg_4703 =>
      show σ (ρ (⟨x, hx⟩ + ⟨x', hx'⟩)) = ψ (⟨x, hx⟩ + ⟨x', hx'⟩)
      rw [map_add, map_add, map_add, ihx, h_arg_4703]
    | mul x x' hx hx' ihx h_arg_4703 =>
      show σ (ρ (⟨x, hx⟩ * ⟨x', hx'⟩)) = ψ (⟨x, hx⟩ * ⟨x', hx'⟩)
      rw [map_mul, map_mul, map_mul, ihx, h_arg_4703]
  let E : exists_chart_for_parameter_fiber B y c₀ := ⟨e' c₀, h_le_734 c₀⟩
  have hE : ρ E = 0 := by
    refine IsIdempotentElem.eq_zero_of_isNilpotent ?_ (hnil _ ?_)
    · rw [IsIdempotentElem, ← sub_eq_zero, ← map_mul, ← map_sub]
      exact h_lt_325 _ (map_mem_extended_ideal ρ _ ((mem_smul_submodule_iff_mem_map _ _ (E * E - E)).mp (h_loc_24403 c₀)))
    · have h1 : ψ E = ψ ⟨e c₀, he c₀⟩ + ψ (E - ⟨e c₀, he c₀⟩) := by
        rw [← map_add]
        congr 1
        abel
      rw [hP2, h1, he₀, zero_add]
      exact eq_zero_of_mem_map_of_annihilated (fun r hr => by
          rw [Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem]
          exact hr)
        (map_mem_extended_ideal ψ 𝔪 ((mem_smul_submodule_iff_mem_map _ _ (E - ⟨e c₀, he c₀⟩)).mp (h_arg_11524 c₀)))
  have h_mem_2492 : b ∈ weighted_polynomial_submodule_of_lattice_pairs := cutoff_mem_adjoin hb
  let T : exists_chart_for_parameter_fiber B y c₀ := ⟨b / y c₀ ^ m, normalized_aeval_mem_chart_1 hb c₀⟩
  let reindexed_coordinate_locus : exists_chart_for_parameter_fiber B y c₀ := E * ⟨(y c / y c₀) ^ m, Subalgebra.pow_mem _ (div_coordinate_mem_chart_1 y c c₀) m⟩
  have hT : ρ T = 0 := by
    have h1 : T - reindexed_coordinate_locus ∈ (𝔪 ^ n).map (algebraMap B (exists_chart_for_parameter_fiber B y c₀)) :=
      (mem_smul_submodule_iff_mem_map _ _ (T - reindexed_coordinate_locus)).mp (hbt c₀)
    have h2 := h_lt_325 _ (map_mem_extended_ideal ρ _ h1)
    rwa [map_sub, map_mul, hE, zero_mul, sub_zero] at h2
  have hbL : Ideal.Quotient.mk grid_data_condition ⟨b, h_mem_2492⟩ = 0 := by
    rw [← hρ T ⟨b, h_mem_2492⟩ m (div_mul_cancel₀ _ (pow_ne_zero _ (hy c₀))), hT, zero_mul]
  have h_loc_17747 : (⟨b, h_mem_2492⟩ : weighted_polynomial_submodule_of_lattice_pairs) ∈ grid_data_condition := Ideal.Quotient.eq_zero_iff_mem.mp hbL
  have hbG : (⟨b, h_mem_2492⟩ : weighted_polynomial_submodule_of_lattice_pairs) ∈ G := hb
  have h_loc_7993 : φ ⟨⟨b, h_mem_2492⟩, hbG⟩ ∈ 𝔪 ^ n₀ • (⊤ : Submodule B (weighted_polynomial_submodule_of_lattice_pairs ⧸ Q)) := by
    obtain ⟨q, hq, x, hx, h_loc_6467⟩ := Submodule.mem_sup.mp h_loc_17747
    have hx' : x ∈ 𝔪 ^ n • (⊤ : Submodule B weighted_polynomial_submodule_of_lattice_pairs) := by
      rw [Ideal.smul_top_eq_map]
      exact hx
    have h1 : φ ⟨⟨b, h_mem_2492⟩, hbG⟩ = (Ideal.Quotient.mkₐ B Q).toLinearMap x := by
      change Ideal.Quotient.mk Q (⟨b, h_mem_2492⟩ : weighted_polynomial_submodule_of_lattice_pairs) = Ideal.Quotient.mk Q x
      rw [← h_loc_6467, map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hq, zero_add]
    rw [h1]
    have h2 := Submodule.mem_map_of_mem (f := (Ideal.Quotient.mkₐ B Q).toLinearMap) hx'
    rw [Submodule.map_smul''] at h2
    exact Submodule.smul_mono (Ideal.pow_le_pow_right (by omega)) le_top h2
  have dedekind_bound_of_eliminant : b ∈ 𝔪 • local_sq_error_cutoff_estimate B y m := by
    have h1 := Submodule.mem_map_of_mem (f := weighted_polynomial_submodule_of_lattice_pairs.val.toLinearMap ∘ₗ G.subtype) (hn₀ _ h_loc_7993)
    rw [Submodule.map_smul''] at h1
    refine Submodule.smul_mono le_rfl ?_ h1
    rintro _ ⟨x, -, rfl⟩
    exact x.2
  have htc : e' c * (y c / y c) ^ m = e' c := by rw [div_self (hy c), one_pow, mul_one]
  have hbc : b / y c ^ m - e' c ∈ 𝔪 • (exists_chart_for_parameter_fiber B y c).toSubmodule := by
    have h1 := hbt c
    simp only [htc] at h1
    exact Submodule.smul_mono (Ideal.pow_le_self hn1) le_rfl h1
  have heq : e c = b / y c ^ m - (b / y c ^ m - e' c) - (e' c - e c) := by ring
  rw [heq]
  exact sub_mem (sub_mem (cutoff_div_pow_mem_ideal_smul 𝔪 dedekind_bound_of_eliminant c) hbc) (h_arg_11524 c)

end w_arith.number_field_valuation_condition_1
