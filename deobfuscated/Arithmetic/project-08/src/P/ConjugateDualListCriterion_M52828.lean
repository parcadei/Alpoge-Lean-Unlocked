module
public import P.PadicClosureEmbedding_M65051
public import P.BaseEstimateOfNormTransform_M82606
public import P.TorsionMatrixEntriesNeZero_M90347
public import P.LogHeightNatCastLeFinrankMulLog_M29282

@[expose] public section

namespace w_arith.Variants_1.is_surjective_mod_prime

open Corollaries_1 UpperHalfPlane CongruenceSubgroup Matrix
open scoped MatrixGroups ModularForm

namespace curve_valuation_of_padic_embedding_and_bounds

variable {p : ℕ} [Fact p.Prime] (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)

theorem tensor_action_mul (g h : SL(2, ZMod p)) (φ : (Fin 3 → ZMod p) → ℂ) :
    tensor_action_1 ρ (g * h) φ = tensor_action_1 ρ g (tensor_action_1 ρ h φ) := by
  funext x
  simp only [tensor_action_1, map_mul, Matrix.mul_apply, Finset.prod_univ_sum, Fintype.piFinset_univ,
    Finset.prod_mul_distrib, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun y _ => ?_
  ring

theorem tensor_action_one (φ : (Fin 3 → ZMod p) → ℂ) : tensor_action_1 ρ 1 φ = φ := by
  funext x
  simp only [tensor_action_1, map_one, Matrix.one_apply, Finset.prod_boole, Finset.mem_univ, true_implies]
  simp [← funext_iff, Finset.sum_ite_eq]

theorem tensor_action_sum {ι : Type*} (g : SL(2, ZMod p)) (s : Finset ι)
    (φ : ι → (Fin 3 → ZMod p) → ℂ) : tensor_action_1 ρ g (∑ i ∈ s, φ i) = ∑ i ∈ s, tensor_action_1 ρ g (φ i) := by
  funext x
  simp only [tensor_action_1, Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_comm

theorem tensor_action_mul_right (g : SL(2, ZMod p)) (φ : (Fin 3 → ZMod p) → ℂ) (c : ℂ) :
    tensor_action_1 ρ g (fun y => φ y * c) = fun x => tensor_action_1 ρ g φ x * c := by
  funext x
  simp only [tensor_action_1, Finset.sum_mul]
  exact Finset.sum_congr rfl fun y _ => by ring

noncomputable def conjugate_dual_list_criterion (l : (Fin 3 → ZMod p) → ℂ) (R : Finset SL(2, ZMod p)) (h : SL(2, ZMod p)) :
    ((Fin 3 → ZMod p) → ℂ) →ₗ[ℂ] ℂ where
  toFun φ := ∑ x, l x * finite_fourier_transform ρ R (tensor_action_1 ρ h φ) x
  map_add' φ ψ := by
    simp only [finite_fourier_transform, tensor_action_1, Finset.sum_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c φ := by
    simp only [finite_fourier_transform, tensor_action_1, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun g _ =>
      Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => by ring

noncomputable def residue_orbit_sum (l : (Fin 3 → ZMod p) → ℂ) (R : Finset SL(2, ZMod p))
    (h : SL(2, ZMod p)) (z : Fin 3 → ZMod p) : ℂ :=
  conjugate_dual_list_criterion ρ l R h fun w => if z = w then 1 else 0

theorem derivation_determinant_sum (l : (Fin 3 → ZMod p) → ℂ) (R : Finset SL(2, ZMod p)) (h : SL(2, ZMod p))
    (φ : (Fin 3 → ZMod p) → ℂ) : conjugate_dual_list_criterion ρ l R h φ = ∑ z, residue_orbit_sum ρ l R h z * φ z := by
  rw [LinearMap.pi_apply_eq_sum_univ (conjugate_dual_list_criterion ρ l R h) φ]
  exact Finset.sum_congr rfl fun z _ => by rw [smul_eq_mul, mul_comm]; rfl

theorem coefficient_sum_mem_subring (A : Subring ℂ) (l : (Fin 3 → ZMod p) → ℂ) (R : Finset SL(2, ZMod p))
    (h : SL(2, ZMod p)) (hl : ∀ x, l x ∈ A) (hρ : ∀ g x y, ρ g x y ∈ A) (z : Fin 3 → ZMod p) :
    residue_orbit_sum ρ l R h z ∈ A := by
  simp only [residue_orbit_sum, conjugate_dual_list_criterion, LinearMap.coe_mk, AddHom.coe_mk, finite_fourier_transform, tensor_action_1,
    Finset.sum_apply]
  refine A.sum_mem fun x _ => A.mul_mem (hl x) (A.sum_mem fun g _ => A.sum_mem fun y _ =>
    A.mul_mem (A.prod_mem fun i _ => hρ _ _ _) (A.sum_mem fun w _ =>
      A.mul_mem (A.prod_mem fun i _ => hρ _ _ _) ?_))
  split_ifs
  exacts [A.one_mem, A.zero_mem]

def special_linear_transform (J : Matrix (Fin 2) (Fin 2) (ZMod p)) (h : SL(2, ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p) :=
  (h⁻¹).1 * J * h.1

theorem valuation_mul_inverse_eq_one (h : SL(2, ZMod p)) : h.1 * (h⁻¹).1 = 1 :=
  congrArg Subtype.val (mul_inv_cancel h)

theorem special_linear_transform_inverse (J : Matrix (Fin 2) (Fin 2) (ZMod p)) (h : SL(2, ZMod p)) :
    special_linear_transform (special_linear_transform J h) h⁻¹ = J := by
  simp only [special_linear_transform, inv_inv]
  calc h.1 * ((h⁻¹).1 * J * h.1) * (h⁻¹).1 = (h.1 * (h⁻¹).1) * J * (h.1 * (h⁻¹).1) := by
        simp only [Matrix.mul_assoc]
    _ = J := by rw [valuation_mul_inverse_eq_one, Matrix.one_mul, Matrix.mul_one]

theorem conjugate_mem_transformed_fiber {J : Matrix (Fin 2) (Fin 2) (ZMod p)} {g : SL(2, ZMod p)}
    (h : SL(2, ZMod p)) (hg : g ∈ special_linear_fiber J) :
    h⁻¹ * g * h ∈ special_linear_fiber (special_linear_transform J h) := by
  simp only [special_linear_fiber, Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
  have shifted_commutator_sandwich_eq_zero : (h⁻¹ * g * h).1 * special_linear_transform J h = (h⁻¹).1 * (g.1 * J) * h.1 := by
    change (h⁻¹).1 * g.1 * h.1 * ((h⁻¹).1 * J * h.1) = _
    calc (h⁻¹).1 * g.1 * h.1 * ((h⁻¹).1 * J * h.1)
        = (h⁻¹).1 * g.1 * (h.1 * (h⁻¹).1) * J * h.1 := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [valuation_mul_inverse_eq_one, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have mul_106 : special_linear_transform J h * (h⁻¹ * g * h).1 = (h⁻¹).1 * (J * g.1) * h.1 := by
    change (h⁻¹).1 * J * h.1 * ((h⁻¹).1 * g.1 * h.1) = _
    calc (h⁻¹).1 * J * h.1 * ((h⁻¹).1 * g.1 * h.1)
        = (h⁻¹).1 * J * (h.1 * (h⁻¹).1) * g.1 * h.1 := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [valuation_mul_inverse_eq_one, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rcases hg with hg | hg
  · exact Or.inl (by rw [shifted_commutator_sandwich_eq_zero, mul_106, hg])
  · exact Or.inr (by rw [shifted_commutator_sandwich_eq_zero, mul_106, hg, Matrix.mul_neg, Matrix.neg_mul])

theorem neg_mem_special_linear_fiber_1 {J : Matrix (Fin 2) (Fin 2) (ZMod p)} {g : SL(2, ZMod p)}
    (hg : g ∈ special_linear_fiber J) : -g ∈ special_linear_fiber J := by
  simp only [special_linear_fiber, Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
  change (-g.1) * J = J * (-g.1) ∨ (-g.1) * J = -(J * (-g.1))
  rw [Matrix.neg_mul, Matrix.mul_neg, neg_inj, neg_neg, neg_eq_iff_eq_neg]
  exact hg

theorem conjugate_representatives_condition {J : Matrix (Fin 2) (Fin 2) (ZMod p)} {R : Finset SL(2, ZMod p)}
    (hR : special_linear_subset_condition J R) (h : SL(2, ZMod p)) :
    special_linear_subset_condition (special_linear_transform J h) (R.image fun g => h⁻¹ * g * h) := by
  refine ⟨fun g' hg' => ?_, fun g' hg' => ?_, fun g' hg' hneg => ?_⟩
  · obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hg'
    exact conjugate_mem_transformed_fiber h (hR.1 hg)
  · have hc := conjugate_mem_transformed_fiber h⁻¹ hg'
    rw [special_linear_transform_inverse, inv_inv] at hc
    rcases hR.2.1 _ hc with h1 | h1
    · exact Or.inl (Finset.mem_image.2 ⟨_, h1, by group⟩)
    · refine Or.inr (Finset.mem_image.2 ⟨_, h1, ?_⟩)
      simp only [mul_neg, neg_mul, neg_inj]
      group
  · obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hg'
    obtain ⟨g₂, hg₂, e⟩ := Finset.mem_image.1 hneg
    have : g₂ = -g := by
      have e' := congrArg (fun x => h * x * h⁻¹) e
      simp only [mul_neg, neg_mul] at e'
      simpa [mul_assoc] using e'
    exact hR.2.2 g hg (this ▸ hg₂)

theorem torsion_condition_transform {J : Matrix (Fin 2) (Fin 2) (ZMod p)} (blo_104 : zmod_two_by_two_matrix_condition J) (h : SL(2, ZMod p)) :
    zmod_two_by_two_matrix_condition (special_linear_transform J h) := by
  have ht : (special_linear_transform J h).trace = J.trace := by
    rw [special_linear_transform, Matrix.trace_mul_cycle, valuation_mul_inverse_eq_one, Matrix.one_mul]
  have hd : (special_linear_transform J h).det = J.det := by
    rw [special_linear_transform, Matrix.det_mul, Matrix.det_mul, h.2, (h⁻¹).2, one_mul, mul_one]
  exact ⟨ht ▸ blo_104.1, fun a => hd ▸ blo_104.2 a⟩

theorem torsion_ne_neg_self (hp : 2 < p) (g : SL(2, ZMod p)) : g ≠ -g := by
  intro hg
  have h1 : (1 : SL(2, ZMod p)) = -1 := by
    calc (1 : SL(2, ZMod p)) = g⁻¹ * g := (inv_mul_cancel g).symm
      _ = g⁻¹ * -g := by rw [← hg]
      _ = -1 := by rw [mul_neg, inv_mul_cancel]
  have h_loc_19828 := congrArg (fun x : SL(2, ZMod p) => x.1 0 0) h1
  change (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) 0 0 = -((1 : Matrix (Fin 2) (Fin 2) (ZMod p)) 0 0)
    at h_loc_19828
  simp only [Matrix.one_apply_eq] at h_loc_19828
  have h2 : ((2 : ℕ) : ZMod p) = 0 := by push_cast; linear_combination h_loc_19828
  rw [ZMod.natCast_eq_zero_iff] at h2
  exact absurd (Nat.le_of_dvd two_pos h2) (by omega)
theorem exists_special_linear_representatives (hp : 2 < p) (J : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    ∃ R, special_linear_subset_condition J R := by
  classical
  let e := Fintype.equivFin SL(2, ZMod p)
  refine ⟨(special_linear_fiber J).filter fun g => e g < e (-g), Finset.filter_subset _ _,
    fun g hg => ?_, fun g hg hg' => ?_⟩
  · have eva_108 : e g ≠ e (-g) := fun h => torsion_ne_neg_self hp g (e.injective h)
    rcases lt_or_gt_of_ne eva_108 with hlt | hlt
    · exact Or.inl (Finset.mem_filter.2 ⟨hg, hlt⟩)
    · exact Or.inr (Finset.mem_filter.2 ⟨neg_mem_special_linear_fiber_1 hg, by rwa [neg_neg]⟩)
  · have h1 := (Finset.mem_filter.1 hg).2
    have h2 := (Finset.mem_filter.1 hg').2
    rw [neg_neg] at h2
    exact lt_asymm h1 h2

theorem representation_transform_eq_double_sum {J : Matrix (Fin 2) (Fin 2) (ZMod p)} {R : Finset SL(2, ZMod p)}
    (hR : special_linear_subset_condition J R) (φ : (Fin 3 → ZMod p) → ℂ) (hφ : tensor_action_1 ρ (-1) φ = φ) :
    representation_transform ρ J φ = finite_fourier_transform ρ R φ + finite_fourier_transform ρ R φ := by
  classical
  have hN : special_linear_fiber J = R ∪ R.image fun g => -g := by
    ext g
    simp only [Finset.mem_union, Finset.mem_image]
    refine ⟨fun hg => ?_, ?_⟩
    · rcases hR.2.1 g hg with h1 | h1
      · exact Or.inl h1
      · exact Or.inr ⟨-g, h1, neg_neg g⟩
    · rintro (h1 | ⟨g', h1, rfl⟩)
      · exact hR.1 h1
      · exact neg_mem_special_linear_fiber_1 (hR.1 h1)
  have hd : Disjoint R (R.image fun g => -g) := by
    rw [Finset.disjoint_left]
    rintro g hg hg'
    obtain ⟨g', h1, rfl⟩ := Finset.mem_image.1 hg'
    exact hR.2.2 g' h1 hg
  rw [representation_transform, hN, Finset.sum_union hd, Finset.sum_image fun a _ b _ h => neg_injective h]
  congr 1
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [← mul_neg_one, tensor_action_mul, hφ]

theorem tensor_action_conjugate_sum (R : Finset SL(2, ZMod p)) (h : SL(2, ZMod p)) (φ : (Fin 3 → ZMod p) → ℂ) :
    finite_fourier_transform ρ R (tensor_action_1 ρ h φ) = tensor_action_1 ρ h (finite_fourier_transform ρ (R.image fun g => h⁻¹ * g * h) φ) := by
  classical
  rw [finite_fourier_transform, finite_fourier_transform, tensor_action_sum, Finset.sum_image fun a _ b _ e => by simpa using e]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [← tensor_action_mul, ← tensor_action_mul]
  congr 1
  group

section Integral

variable {L : Subfield ℂ} {v : AbsoluteValue L ℝ} (wed_100 : IsNonarchimedean v)

theorem standard_character_mem_local_subring (hζ : (ZMod.stdAddChar (1 : ZMod p) : ℂ) ∈ L) :
    (ZMod.stdAddChar (1 : ZMod p) : ℂ) ∈ nonarchimedean_modular_form_bound.finite_place_subring wed_100 := by
  refine ⟨⟨_, hζ⟩, rfl, le_of_eq ?_⟩
  have ten_101 : ((ZMod.stdAddChar (1 : ZMod p) : ℂ)) ^ p = 1 := by
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_self, AddChar.map_zero_eq_one]
  have hL : (⟨_, hζ⟩ : L) ^ p = 1 := Subtype.ext (by simpa using ten_101)
  have hv1 : v ⟨_, hζ⟩ ^ p = 1 := by rw [← map_pow, hL, map_one]
  exact (pow_eq_one_iff_of_nonneg (v.nonneg _) (Fact.out : p.Prime).ne_zero).1 hv1

theorem representation_entry_mem_local_subring (hW : representation_condition ρ) (hζ : (ZMod.stdAddChar (1 : ZMod p) : ℂ) ∈ L)
    (h_loc_17970 : ∀ a : L, (a : ℂ) = p → v a = 1) (g : SL(2, ZMod p)) (x y : ZMod p) :
    ρ g x y ∈ nonarchimedean_modular_form_bound.finite_place_subring wed_100 := by
  have hc : prime_complex_subring p ≤ nonarchimedean_modular_form_bound.finite_place_subring wed_100 :=
    Subring.closure_le.2 (Set.singleton_subset_iff.2 (standard_character_mem_local_subring wed_100 hζ))
  obtain ⟨a, ha, hav⟩ := hc (hW.2.1 g x y)
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hp1 : v (p : L) = 1 := h_loc_17970 _ (by simp)
  refine ⟨a / (p : L) ^ 2, ?_, ?_⟩
  · push_cast
    rw [ha]
    field_simp
  · rw [map_div₀, map_pow, hp1, one_pow, div_one]
    exact hav

end Integral

def polynomials_over_subfield (A : Subring ℂ) : Subring (PowerSeries ℂ) where
  carrier := {P | ∀ i, P.coeff i ∈ A}
  mul_mem' {P Q} hP hQ i := by
    rw [PowerSeries.coeff_mul]
    exact A.sum_mem fun x _ => A.mul_mem (hP _) (hQ _)
  one_mem' i := by
    rw [PowerSeries.coeff_one]
    split_ifs
    exacts [A.one_mem, A.zero_mem]
  add_mem' {P Q} hP hQ i := by
    rw [map_add]
    exact A.add_mem (hP i) (hQ i)
  zero_mem' i := by
    rw [map_zero]
    exact A.zero_mem
  neg_mem' {P} hP i := by
    rw [map_neg]
    exact A.neg_mem (hP i)

theorem power_sum_coeff_mem_subring (A : Subring ℂ) {X : Type*} [Fintype X] (c : X → ℂ) (P : X → PowerSeries ℂ)
    (hc : ∀ z, c z ∈ A) (hP : ∀ z i, (P z).coeff i ∈ A) (n i : ℕ) :
    ((∑ z, c z • P z) ^ n).coeff i ∈ A := by
  have hmem : (∑ z, c z • P z) ∈ polynomials_over_subfield A := by
    refine (polynomials_over_subfield A).sum_mem fun z _ j => ?_
    rw [PowerSeries.coeff_smul, smul_eq_mul]
    exact A.mul_mem (hc z) (hP z j)
  exact (polynomials_over_subfield A).pow_mem hmem n i

theorem leading_coeff_and_order_of_power (P : PowerSeries ℂ) (r n : ℕ) (hP : ∀ i < r, P.coeff i = 0) :
    (P ^ n).coeff (n * r) = P.coeff r ^ n ∧ ∀ i < n * r, (P ^ n).coeff i = 0 := by
  obtain ⟨Q, rfl⟩ := PowerSeries.X_pow_dvd_iff.2 hP
  have hQ : (PowerSeries.X ^ r * Q).coeff r = Q.coeff 0 := by
    simp [PowerSeries.coeff_X_pow_mul']
  rw [hQ, mul_pow, ← pow_mul, mul_comm r n]
  refine ⟨?_, fun i hi => ?_⟩
  · simp [PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_zero_eq_constantCoeff_apply]
  · simp [PowerSeries.coeff_X_pow_mul', show ¬ n * r ≤ i by omega]

theorem slash_linear_combination {X : Type*} [Fintype X] (k : ℤ) (γ : SL(2, ℤ)) (c : X → ℂ) (F : X → ℍ → ℂ) :
    (fun τ => ∑ z, c z * F z τ) ∣[k] γ = fun τ => ∑ z, c z * (F z ∣[k] γ) τ := by
  funext τ
  simp only [ModularForm.SL_slash_apply, Finset.sum_mul, mul_assoc]

theorem slash_pow (k : ℤ) (n : ℕ) (γ : SL(2, ℤ)) (F : ℍ → ℂ) :
    (F ^ n) ∣[(n : ℤ) * k] γ = (F ∣[k] γ) ^ n := by
  funext τ
  simp only [ModularForm.SL_slash_apply, Pi.pow_apply]
  rw [mul_pow, ← zpow_natCast (denom γ τ ^ (-k)), ← _root_.zpow_mul]
  ring_nf

theorem slash_neg_one_of_even (k : ℤ) (hk : Even k) (F : ℍ → ℂ) : F ∣[k] (-1 : SL(2, ℤ)) = F := by
  funext τ
  rw [ModularForm.SL_slash_apply]
  have h1 : (-1 : SL(2, ℤ)) • τ = τ := by rw [ModularGroup.SL_neg_smul, one_smul]
  have h2 : denom (-1 : SL(2, ℤ)) τ = -1 := by simp [denom]
  rw [h1, h2, hk.neg.neg_one_zpow, mul_one]

theorem pairing_tensor_action (l : (Fin 3 → ZMod p) → ℂ) (R : Finset SL(2, ZMod p)) (h : SL(2, ZMod p))
    (φ : (Fin 3 → ZMod p) → ℂ) : conjugate_dual_list_criterion ρ l R 1 (tensor_action_1 ρ h φ) = conjugate_dual_list_criterion ρ l R h φ := by
  simp only [conjugate_dual_list_criterion, LinearMap.coe_mk, AddHom.coe_mk, tensor_action_one]

omit [Fact p.Prime] in
theorem level_mem_strict_periods : (p : ℝ) ∈ (Gamma p : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
  rw [strictPeriods_Gamma]
  exact AddSubgroup.mem_zmultiples _

theorem q_expansion_linear_combination {k : ℤ} {X : Type*} [Fintype X] (f : X → ModularForm (Gamma p) k)
    (c : X → ℂ) : qExpansion p ⇑(∑ z, c z • f z) = ∑ z, c z • qExpansion p (f z) := by
  have hh : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  rw [← ModularForm.qExpansionAddHom_apply hh level_mem_strict_periods, map_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [ModularForm.qExpansionAddHom_apply, FunLike.coe_smul,
    ModularForm.qExpansion_smul hh level_mem_strict_periods]

end curve_valuation_of_padic_embedding_and_bounds

open curve_valuation_of_padic_embedding_and_bounds in
theorem number_field_dedekind_property : curve_valuation_of_padic_embedding_and_bounds := by
  intro h_le_1485 h_arg_3889 h_loc_15771 h_arg_802 h_loc_6093 h_arg_8597 p n s k _ κ ρ J F _ _ φ j τ w hp hT hS hW blo_104 hj hw hwp hsum
  have h_le_7115 : 20 ≤ p := by
    have h := Corollaries_1.modular_form_estimates.large_prime_power_lower_bound hp
    have h_le_6587 : (20 : ℝ) ≤ p := le_trans (by norm_num) h
    exact_mod_cast h_le_6587
  have hp2 : 2 < p := by omega
  obtain ⟨m, rfl⟩ : ∃ m, k = 2 * m := by
    rcases hT.2.2 with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩
    exacts [⟨1, rfl⟩, ⟨5, rfl⟩]
  have h_loc_19529 := h_le_1485 p n s (2 * m) κ ρ h_le_7115 hT hS hW
  have hfix : ∀ τ', tensor_action_1 ρ (-1) (torsion_coordinate_value κ s τ') = torsion_coordinate_value κ s τ' := by
    intro τ'
    funext x
    have h := h_loc_19529.1 (-1 : SL(2, ℤ)) τ' x
    rw [slash_neg_one_of_even _ ⟨(m : ℤ), by push_cast; ring⟩] at h
    have is_unit_of_matrix_base_change : SpecialLinearGroup.map (Int.castRingHom (ZMod p)) (-1 : SL(2, ℤ)) = -1 := by
      ext i j
      simp
    rw [is_unit_of_matrix_base_change] at h
    exact h.symm
  obtain ⟨R, hR⟩ := exists_special_linear_representatives hp2 J
  have h_loc_2946 : ∀ x, finite_fourier_transform ρ R (torsion_coordinate_value κ s τ) x = 0 := by
    intro x
    have h1 := congrFun (representation_transform_eq_double_sum ρ hR _ (hfix τ)) x
    have h2 : representation_transform ρ J (torsion_coordinate_value κ s τ) x = 0 := by
      have e : torsion_coordinate_value (p := p) κ s τ = fun y => period_coordinate_value κ τ y * ModularForm.eta τ ^ s := rfl
      have h3 := congrFun hsum x
      simp only [representation_transform, Finset.sum_apply, Pi.zero_apply] at h3
      rw [e, representation_transform, Finset.sum_apply]
      simp only [tensor_action_mul_right, ← Finset.sum_mul, h3, zero_mul]
    rw [h2, Pi.add_apply] at h1
    linear_combination -h1 / 2
  obtain ⟨L, v, wed_100, h_loc_8339, hζ, h_ne_41, h_loc_17970, S, h_le_2444, h_arg_13304⟩ := h_loc_6093 F φ j w p (p ^ 7) hwp hw
  have h_le_5125 := representation_entry_mem_local_subring ρ wed_100 hW hζ h_loc_17970
  have h_loc_21044 := fun h : SL(2, ZMod p) =>
    h_arg_802 p n s (2 * m) κ ρ (special_linear_transform J h) (R.image fun g => h⁻¹ * g * h) h L v hp hT hS hW
      (torsion_condition_transform blo_104 h).1 (torsion_matrix_entries_ne_zero (torsion_condition_transform blo_104 h)).1
      (torsion_matrix_entries_ne_zero (torsion_condition_transform blo_104 h)).2
      (conjugate_representatives_condition hR h) wed_100 hζ h_loc_17970
  choose h_loc_24651 h_loc_15828 using fun h x => (h_loc_21044 h).1 x
  have h_le_7853 : Fintype.card SL(2, ZMod p) ≤ p ^ 4 := by
    calc Fintype.card SL(2, ZMod p) ≤ Fintype.card (Matrix (Fin 2) (Fin 2) (ZMod p)) :=
          Fintype.card_le_of_injective _ Subtype.val_injective
      _ = p ^ 4 := by
          change Fintype.card (Fin 2 → Fin 2 → ZMod p) = p ^ 4
          simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin]
          ring
  obtain ⟨l, level_ne_one, h_le_8002⟩ := h_arg_8597 L v (Fin 3 → ZMod p) (Finset.univ.image h_loc_24651) wed_100
    (fun u hu x => by
      obtain ⟨h, -, rfl⟩ := Finset.mem_image.1 hu
      exact (h_loc_15828 h x).2)
    (fun u hu => by
      obtain ⟨h, -, rfl⟩ := Finset.mem_image.1 hu
      obtain ⟨x, a, ha, hva⟩ := (h_loc_21044 h).2
      exact ⟨x, by rwa [show h_loc_24651 h x = a from Subtype.ext ((h_loc_15828 h x).1.trans ha.symm)]⟩)
    ⟨S, lt_of_le_of_lt (by
      calc (Finset.univ.image h_loc_24651).card * Fintype.card (Fin 3 → ZMod p)
          ≤ p ^ 4 * p ^ 3 := Nat.mul_le_mul (Finset.card_image_le.trans h_le_7853) (by simp [ZMod.card])
        _ = p ^ 7 := by ring) h_le_2444, h_arg_13304⟩
  choose f hf1 hf2 h_loc_17662 h_arg_14818 using h_arg_3889 p n s (2 * m) κ ρ h_le_7115 hT hS hW
  set h_le_120 : (Fin 3 → ZMod p) → ℂ := fun x => (l x : ℂ) with h_loc_11375
  have h_loc_10252 : ∀ x, h_le_120 x ∈ nonarchimedean_modular_form_bound.finite_place_subring wed_100 := fun x => ⟨l x, rfl, level_ne_one x⟩
  let V : SL(2, ZMod p) → ModularForm (Gamma p) ((2 * m : ℕ) : ℤ) :=
    fun h => ∑ z, residue_orbit_sum ρ h_le_120 R h z • f z
  have h_loc_10563 : ∀ h τ', V h τ' = conjugate_dual_list_criterion ρ h_le_120 R h (torsion_coordinate_value κ s τ') := by
    intro h τ'
    rw [derivation_determinant_sum]
    simp [V, hf1]
  have h_loc_6759 : ∀ γ : SL(2, ℤ), ⇑(V 1) ∣[((2 * m : ℕ) : ℤ)] γ =
      ⇑(V (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ)) := by
    intro γ
    have e1 : ⇑(V 1) = fun τ' => ∑ z, residue_orbit_sum ρ h_le_120 R 1 z * (fun τ'' => torsion_coordinate_value κ s τ'' z) τ' := by
      funext τ'
      simp [V, hf1]
    rw [e1, slash_linear_combination]
    funext τ'
    rw [h_loc_10563]
    simp only [h_loc_19529.1 γ τ']
    rw [← derivation_determinant_sum, pairing_tensor_action]
  have hh : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have h_le_5332 : ((6 : ℕ) : ℤ) * ((2 * m : ℕ) : ℤ) = ((12 * m : ℕ) : ℤ) := by push_cast; ring
  let G : ModularForm (Gamma p) ((12 * m : ℕ) : ℤ) := ModularForm.mcast h_le_5332 ((V 1).pow 6)
  have h_loc_16674 : ⇑G = ⇑(V 1) ^ 6 := ModularForm.coe_pow (V 1) 6
  have hG : ∀ γ : SL(2, ℤ), ⇑G ∣[((12 * m : ℕ) : ℤ)] γ =
      ⇑((V (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ)).pow 6) := by
    intro γ
    rw [h_loc_16674, ← h_le_5332, slash_pow, h_loc_6759, ModularForm.coe_pow]
  have h_mem_205 : ∀ γ : SL(2, ℤ), qExpansion p (⇑G ∣[((12 * m : ℕ) : ℤ)] γ) =
      (∑ z, residue_orbit_sum ρ h_le_120 R (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ) z •
        qExpansion p (f z)) ^ 6 := by
    intro γ
    rw [hG, ModularForm.qExpansion_pow hh level_mem_strict_periods, q_expansion_linear_combination]
  have hfA : ∀ z i, (qExpansion p (f z)).coeff i ∈ nonarchimedean_modular_form_bound.finite_place_subring wed_100 := by
    intro z i
    obtain ⟨a, ha⟩ := hf2 z i
    rw [ha]
    exact intCast_mem _ a
  have hint : ∀ (γ : SL(2, ℤ)) (i : ℕ), ∃ a : L,
      (qExpansion p (⇑G ∣[((12 * m : ℕ) : ℤ)] γ)).coeff i = a ∧ v a ≤ 1 := by
    intro γ i
    rw [h_mem_205]
    obtain ⟨a, ha, hva⟩ := power_sum_coeff_mem_subring _ _ _
      (coefficient_sum_mem_subring ρ _ h_le_120 R _ h_loc_10252 h_le_5125) hfA 6 i
    exact ⟨a, ha.symm, hva⟩
  have hlead : ∀ γ : SL(2, ℤ), ∃ (r : ℕ) (a : L), v a = 1 ∧
      (qExpansion p (⇑G ∣[((12 * m : ℕ) : ℤ)] γ)).coeff r = a ∧
      ∀ i < r, (qExpansion p (⇑G ∣[((12 * m : ℕ) : ℤ)] γ)).coeff i = 0 := by
    intro γ
    rw [h_mem_205]
    set h := SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ
    set P := ∑ z, residue_orbit_sum ρ h_le_120 R h z • qExpansion p (f z) with hP
    have h_le_8165 : ∀ i, P.coeff i = ∑ z, residue_orbit_sum ρ h_le_120 R h z * (qExpansion p (f z)).coeff i := by
      intro i
      simp [P, map_sum]
    have hP0 : ∀ i < (n + s * p) / 24, P.coeff i = 0 := fun i hi => by
      rw [h_le_8165]
      simp [h_loc_17662 _ _ hi]
    have h_le_7967 : P.coeff ((n + s * p) / 24) = ((∑ x, l x * h_loc_24651 h x : L) : ℂ) := by
      rw [h_le_8165]
      simp only [h_arg_14818]
      change ∑ z, residue_orbit_sum ρ h_le_120 R h z * residue_triple_sum n κ z = _
      rw [← derivation_determinant_sum]
      simp only [conjugate_dual_list_criterion, LinearMap.coe_mk, AddHom.coe_mk, tensor_action_conjugate_sum]
      push_cast
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [(h_loc_15828 h x).1]
    obtain ⟨abv_100, hei_109⟩ := leading_coeff_and_order_of_power P _ 6 hP0
    have hunit : v (∑ x, l x * h_loc_24651 h x) = 1 := h_le_8002 _ (Finset.mem_image_of_mem _ (Finset.mem_univ h))
    refine ⟨6 * ((n + s * p) / 24), (∑ x, l x * h_loc_24651 h x) ^ 6, by rw [map_pow, hunit, one_pow],
      ?_, hei_109⟩
    rw [abv_100, h_le_7967]
    push_cast
    rfl
  obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_pow_nat_eq (ModularForm.discriminant τ)⁻¹ (by norm_num : 0 < 12)
  have hΔ := ModularForm.discriminant_ne_zero τ
  have hμ0 : μ ≠ 0 := by
    rintro rfl
    rw [zero_pow (by norm_num)] at hμ
    exact hΔ (inv_eq_zero.1 hμ.symm)
  have eva_108 := (h_loc_15771 p m G L v τ μ ⟨φ j, h_loc_8339 j⟩ 1 (by omega) wed_100 hμ0 (by
      change φ j = μ ^ 12 * ModularForm.E₄ τ ^ 3
      rw [hμ, ← hj]
      field_simp) (by
      rw [hμ]
      simp [hΔ]) hint).2 (by
      rw [map_one]
      exact h_ne_41 _ rfl) hlead
  apply eva_108
  have e1 : G τ = (V 1 τ) ^ 6 := by
    rw [h_loc_16674]
    rfl
  rw [e1, h_loc_10563]
  simp [conjugate_dual_list_criterion, tensor_action_one, h_loc_2946]

end w_arith.Variants_1.is_surjective_mod_prime
