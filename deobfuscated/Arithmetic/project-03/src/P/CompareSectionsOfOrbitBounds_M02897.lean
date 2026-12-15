module

public import P.IsEtalePolynomialPresentation_M94985

@[expose] public section

namespace w_arith.AbelianHeights_1.valuation_level_condition

variable {p : ℕ} {A K V : Type} [CommRing A] [CommRing K] [CommRing V]

private theorem compare_sections_of_orbit_bounds {T : Type} [SetLike T K] [SubringClass T K] (s : T) {a b : K}
    (ha : a ∈ s) (hb : b ∈ s) : compare_local_sections p a b ∈ s :=
  sum_mem fun _ _ => mul_mem (mul_mem (pow_mem ha _) (pow_mem hb _)) (natCast_mem _ _)

private theorem delta_neg {π : A →+* K} {ε : K} {δ : A → K} (h : FrobeniusDerivation p π ε δ) (a : A) :
    δ (-a) = ε * compare_local_sections p (π a) (π (-a)) - δ a := by
  have := h.map_add a (-a)
  rw [add_neg_cancel, h.map_zero_1] at this
  linear_combination -this

private theorem exists_ring_hom_lift {first : V →+* K} {second : V → K} {ε : K}
    (hV : FrobeniusDerivation p first ε second) (hbij : Function.Bijective fun v => (first v, second v))
    {π : A →+* K} {δ : A → K} (hδ : FrobeniusDerivation p π ε δ) :
    ∃ ξ : A →+* V, ∀ a, first (ξ a) = π a ∧ second (ξ a) = δ a := by
  choose f hf using fun a => hbij.2 (π a, δ a)
  simp only [Prod.ext_iff] at hf
  have eq_limit_of_normalized_gap {v w : V} (h₁ : first v = first w) (h₂ : second v = second w) : v = w :=
    hbij.1 (Prod.ext h₁ h₂)
  refine ⟨{
      toFun := f
      map_one' := eq_limit_of_normalized_gap ?_ ?_
      map_mul' a b := eq_limit_of_normalized_gap ?_ ?_
      map_zero' := eq_limit_of_normalized_gap ?_ ?_
      map_add' a b := eq_limit_of_normalized_gap ?_ ?_ }, hf⟩ <;>
  simp only [hf, map_one, map_mul, map_zero, map_add, hV.map_one_1, hV.map_mul, hV.map_zero_1,
    hV.map_add, hδ.map_one_1, hδ.map_mul, hδ.map_zero_1, hδ.map_add]

theorem polynomial_relation_condition_for_sections : polynomial_relation_condition_50 := by
  intro h_arg_5570 h_loc_10639 p _ g n n' ι B S R K _ _ _ _ _ _ _ 𝒟 Γ φ t z δ ϖ hφ h_loc_17562
  have hp : p.Prime := Fact.out
  obtain ⟨δ₀, hlift, heq⟩ := h_loc_17562
  obtain ⟨V, _, first, second, hV, hbij⟩ := h_arg_5570 p K 1
  have eq_limit_of_normalized_gap {v w : V} (h₁ : first v = first w) (h₂ : second v = second w) : v = w :=
    hbij.1 (Prod.ext h₁ h₂)
  set K₀ := (algebraMap R K).range
  obtain ⟨τ₀, h_loc_6163⟩ := hbij.2 (algebraMap R K t, algebraMap R K z)
  obtain ⟨τ₁, hτ₁⟩ := hbij.2
    (algebraMap R K ↑t⁻¹, algebraMap R K (-((↑t⁻¹ : R) ^ p * (↑t⁻¹ : R) ^ p * z)))
  simp only [Prod.ext_iff] at h_loc_6163 hτ₁
  have h_loc_2135 : τ₀ * τ₁ = 1 := by
    have ht : (t : R) ^ p * (↑t⁻¹ : R) ^ p = 1 := by rw [← mul_pow, Units.mul_inv, one_pow]
    refine eq_limit_of_normalized_gap ?_ ?_
    · rw [map_mul, h_loc_6163.1, hτ₁.1, ← map_mul, Units.mul_inv, map_one, map_one]
    · rw [hV.map_mul, h_loc_6163.1, h_loc_6163.2, hτ₁.1, hτ₁.2, hV.map_one_1, ← map_pow, ← map_pow, ← map_mul,
        ← map_mul, ← map_add]
      rw [show (t : R) ^ p * -((↑t⁻¹ : R) ^ p * (↑t⁻¹ : R) ^ p * z) + (↑t⁻¹ : R) ^ p * z = 0 by
        linear_combination (-((↑t⁻¹ : R) ^ p * z)) * ht, map_zero]
  let τ : Vˣ := ⟨τ₀, τ₁, h_loc_2135, by rwa [mul_comm]⟩
  have h_loc_15793 (d : ℤ) : first ((τ ^ d : Vˣ) : V) = algebraMap R K ((t ^ d : Rˣ) : R) := by
    have h₁ : Units.map (first : V →* K) τ = Units.map (algebraMap R K : R →* K) t :=
      Units.ext h_loc_6163.1
    have := congrArg (fun u : Kˣ => ((u ^ d : Kˣ) : K)) h₁
    simpa only [← map_zpow, Units.coe_map, MonoidHom.coe_coe] using this
  have hτ : (τ : V) = τ₀ := rfl
  have hτ' : ((τ⁻¹ : Vˣ) : V) = τ₁ := rfl
  have hK {x : R} : algebraMap R K x ∈ K₀ := ⟨x, rfl⟩
  have h_loc_13279 (d : ℤ) : second ((τ ^ d : Vˣ) : V) ∈ K₀ := by
    have hmul {v w : V} (wed_100 : first v ∈ K₀) (hv' : second v ∈ K₀) (hw : first w ∈ K₀)
        (hw' : second w ∈ K₀) : second (v * w) ∈ K₀ := by
      rw [hV.map_mul]
      exact add_mem (mul_mem (pow_mem wed_100 _) hw') (mul_mem (pow_mem hw _) hv')
    induction d using Int.induction_on with
    | zero => rw [zpow_zero, Units.val_one, hV.map_one_1]; exact zero_mem _
    | succ i hi =>
      rw [zpow_add_one, Units.val_mul]
      exact hmul (by rw [h_loc_15793]; exact hK) hi (by rw [hτ, h_loc_6163.1]; exact hK)
        (by rw [hτ, h_loc_6163.2]; exact hK)
    | pred i hi =>
      rw [zpow_sub_one, Units.val_mul]
      exact hmul (by rw [h_loc_15793]; exact hK) hi (by rw [hτ', hτ₁.1]; exact hK)
        (by rw [hτ', hτ₁.2]; exact hK)
  obtain ⟨ξ, hξ⟩ := exists_ring_hom_lift hV hbij (π := 𝒟.red) (δ := δ₀)
    (by simpa only [map_one] using hlift.is_frobenius_derivation)
  obtain ⟨coordinate_values, h_loc_11991⟩ := Γ.twist V ξ τ
  have hhom (d : ℤ) (v : S) (wed_100 : v ∈ Γ.degree d) : first (coordinate_values v) = φ.onFun (𝒟.red v) ∧
      second (coordinate_values v) = algebraMap R K ((t ^ d : Rˣ) : R) ^ p * δ₀ v +
        𝒟.red v ^ p * second ((τ ^ d : Vˣ) : V) := by
    rw [h_loc_11991 d v wed_100, map_mul, hV.map_mul, h_loc_15793, (hξ v).1, (hξ v).2, hφ d v wed_100,
      Algebra.smul_def]
    exact ⟨rfl, rfl⟩
  have hρ : ∀ v, first (coordinate_values v) = φ.onFun (𝒟.red v) := DFunLike.congr_fun
    (AddMonoidHom.eq_of_eqOn_dense (f := (first.comp coordinate_values).toAddMonoidHom)
      (g := (φ.onFun.comp 𝒟.red).toAddMonoidHom) Γ.degree_closure_eq_top fun v wed_100 =>
        (hhom _ v (Set.mem_iUnion.1 wed_100).choose_spec).1)
  set η : S → K := fun v => second (coordinate_values v)
  have h_loc_6048 (d : ℤ) (v : S) (wed_100 : v ∈ Γ.degree d) : η v = algebraMap R K ((t ^ d : Rˣ) : R) ^ p *
      δ₀ v + 𝒟.red v ^ p * second ((τ ^ d : Vˣ) : V) := (hhom d v wed_100).2
  have hη : FrobeniusDerivation p (φ.onFun.comp 𝒟.red) 1 η := by
    rw [show φ.onFun.comp 𝒟.red = first.comp coordinate_values from RingHom.ext fun v => (hρ v).symm]
    exact hV.comp coordinate_values
  have hK₀ (b : B) : φ.onFun (𝒟.red (algebraMap B S b)) ∈ K₀ :=
    ⟨φ.map_additive_coeffs (𝒟.base b), by rw [𝒟.residue_expansion_of_constant, φ.on_fun_algebra_map]⟩
  have hbase (b : B) : η (algebraMap B S b) ∈ K₀ := by
    have hb : b ∈ AddSubgroup.closure (⋃ d, Γ.graded_pieces d) := Γ.closure_union_eq_top ▸ trivial
    induction hb using AddSubgroup.closure_induction with
    | mem x hx =>
      obtain ⟨d, hx⟩ := Set.mem_iUnion.1 hx
      rw [h_loc_6048 d _ (Γ.algebraMap_mem d x hx), hlift.map_algebraMap, 𝒟.residue_expansion_of_constant]
      exact add_mem (mul_mem (pow_mem hK _) hK) (mul_mem (pow_mem hK _) (h_loc_13279 d))
    | zero => rw [map_zero, hη.map_zero_1]; exact zero_mem _
    | add x y _ _ hx hy =>
      rw [map_add, hη.map_add]
      exact sub_mem (add_mem hx hy) (mul_mem (one_mem _) (compare_sections_of_orbit_bounds _ (hK₀ x) (hK₀ y)))
    | neg x _ hx =>
      rw [map_neg, delta_neg hη]
      exact sub_mem (mul_mem (one_mem _) (compare_sections_of_orbit_bounds _ (hK₀ x) (map_neg (algebraMap B S) x ▸
        hK₀ (-x)))) hx
  choose δ' prime_measure_eq_3 using hbase
  refine ⟨δ', ⟨fun a b => 𝒟.injective ?_, fun a b => 𝒟.injective ?_⟩, fun b hb => 𝒟.injective ?_,
    η, by rw [map_one]; exact hη, fun b => (prime_measure_eq_3 b).symm, ?_, ?_⟩
  · simp only [prime_measure_eq_3, map_add, hη.map_add, map_sub, map_mul, map_one, RingHom.comp_apply,
      map_compare_local_sections, 𝒟.residue_expansion_of_constant, φ.on_fun_algebra_map]
  · simp only [prime_measure_eq_3, map_mul, hη.map_mul, map_add, map_pow, RingHom.comp_apply,
      𝒟.residue_expansion_of_constant, φ.on_fun_algebra_map]
  · rw [prime_measure_eq_3, h_loc_6048 1 _ (Γ.algebraMap_mem 1 b hb), zpow_one, zpow_one, hτ, h_loc_6163.2,
      hlift.map_algebraMap, 𝒟.residue_expansion_of_constant]
    simp only [map_add, map_mul, map_pow]
    ring
  · intro c v wed_100
    have h_loc_19504 (x : S) (hx : x ∈ 𝒟.local_ideal_lift c) : φ.onFun (𝒟.red x) ∈ 𝒟.exists_chart_for_parameter_fiber c :=
      φ.maps_to_parameter_fiber c _ (𝒟.reduction_mem_chart c x hx)
    suffices ∀ x ∈ AddSubgroup.closure ((⋃ d, Γ.degree d) ∩ 𝒟.local_ideal_lift c),
        x ∈ 𝒟.local_ideal_lift c ∧ 𝒟.pole c ^ n * η x ∈ 𝒟.exists_chart_for_parameter_fiber c from
      (this v (Γ.local_member_condition c v wed_100)).2
    intro x hx
    induction hx using AddSubgroup.closure_induction with
    | mem x hx =>
      obtain ⟨d, hd⟩ := Set.mem_iUnion.1 hx.1
      obtain ⟨r, hr⟩ := h_loc_13279 d
      refine ⟨hx.2, ?_⟩
      rw [h_loc_6048 d x hd, ← hr]
      rw [mul_add, mul_left_comm]
      exact add_mem (mul_mem (pow_mem (Subalgebra.algebraMap_mem _ _) _)
        (hlift.pole_pow_mul_deriv_mem c x hx.2)) (mul_mem (pow_mem (𝒟.homogeneous_coordinate_mem c) _)
          (mul_mem (pow_mem (𝒟.reduction_mem_chart c x hx.2) _) (Subalgebra.algebraMap_mem _ _)))
    | zero => exact ⟨zero_mem _, by rw [hη.map_zero_1, mul_zero]; exact zero_mem _⟩
    | add x y _ _ hx hy =>
      refine ⟨add_mem hx.1 hy.1, ?_⟩
      rw [hη.map_add, mul_sub, mul_add]
      exact sub_mem (add_mem hx.2 hy.2) (mul_mem (pow_mem (𝒟.homogeneous_coordinate_mem c) _)
        (mul_mem (one_mem _) (compare_sections_of_orbit_bounds _ (h_loc_19504 x hx.1) (h_loc_19504 y hy.1))))
    | neg x _ hx =>
      refine ⟨neg_mem hx.1, ?_⟩
      rw [delta_neg hη, mul_sub]
      exact sub_mem (mul_mem (pow_mem (𝒟.homogeneous_coordinate_mem c) _)
        (mul_mem (one_mem _) (compare_sections_of_orbit_bounds _ (h_loc_19504 x hx.1) (h_loc_19504 _ (neg_mem hx.1))))) hx.2
  · intro v b
    set D := 𝒟.field b
    let F : S →+ K := AddMonoidHom.mk' (fun v => φ.onFun (𝒟.red v) ^ (p - 1) *
        D (φ.onFun (𝒟.red v)) + D (η v) - ∑ a, 𝒟.field a (φ.onFun (𝒟.red v)) ^ p *
          (ϖ a : Fin g → K) b) fun v w => by
      simp only [map_add, hη.map_add, map_sub, one_mul, RingHom.comp_apply,
        h_loc_10639 p hp R K, add_pow_char, add_mul, Finset.sum_add_distrib]
      ring
    have hF : F = 0 := AddMonoidHom.eq_of_eqOn_dense Γ.degree_closure_eq_top fun v wed_100 => by
      obtain ⟨d, hd⟩ := Set.mem_iUnion.1 wed_100
      obtain ⟨r, hr⟩ := h_loc_13279 d
      have e := heq v b
      rw [map_one, one_mul] at e
      have h_loc_1476 (f : Derivation R K K) (c : R) (x : K) :
          f (algebraMap R K c * x) = algebraMap R K c * f x := by
        rw [f.leibniz, f.map_algebraMap, smul_zero, add_zero, smul_eq_mul]
      have h_loc_6066 : D (𝒟.red v ^ p * algebraMap R K r) = 0 := by
        rw [D.leibniz, D.map_algebraMap, D.leibniz_pow, nsmul_eq_mul, CharP.cast_eq_zero,
          zero_mul, smul_zero, smul_zero, zero_add]
      have hu : algebraMap R K ((t ^ d : Rˣ) : R) ^ (p - 1) * algebraMap R K ((t ^ d : Rˣ) : R) =
          algebraMap R K ((t ^ d : Rˣ) : R) ^ p := pow_sub_one_mul hp.ne_zero _
      simp only [F, AddMonoidHom.mk'_apply, AddMonoidHom.zero_apply, h_loc_6048 d v hd, ← hr,
        hφ d v hd, Algebra.smul_def]
      rw [map_add, h_loc_6066, add_zero, ← map_pow, h_loc_1476, h_loc_1476, map_pow]
      simp only [h_loc_1476, mul_pow, mul_assoc, ← Finset.mul_sum]
      linear_combination algebraMap R K ((t ^ d : Rˣ) : R) ^ p * e +
        𝒟.red v ^ (p - 1) * D (𝒟.red v) * hu
    have := DFunLike.congr_fun hF v
    simp only [F, AddMonoidHom.mk'_apply, AddMonoidHom.zero_apply, sub_eq_zero] at this
    rw [map_one, one_mul]
    exact this

end w_arith.AbelianHeights_1.valuation_level_condition
