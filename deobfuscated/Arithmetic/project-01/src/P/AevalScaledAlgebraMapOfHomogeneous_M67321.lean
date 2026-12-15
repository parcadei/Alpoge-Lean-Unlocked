module
public import P.NormalizedAevalMemChart_M58367
public import P.WittGrowthCondition_M00354
public import Mathlib.RingTheory.Smooth.Flat
public import Mathlib.LinearAlgebra.TensorProduct.Quotient
public import Mathlib.Algebra.Polynomial.Laurent

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open MvPolynomial w_arith.number_field_valuation_condition_1 TensorProduct

variable {B K ι ν : Type} [CommRing B] [Field K] [Algebra B K] {g : ℕ}

theorem aeval_scaled_algebra_map_of_homogeneous {S : Type} [CommRing S] [Algebra B S] {G : MvPolynomial ι B}
    {n : ℕ} (hG : G.IsHomogeneous n) (r : S) (x : ι → S) :
    aeval (fun a => r * x a) G = r ^ n * aeval x G := by
  classical
  conv_lhs => rw [G.as_sum]
  conv_rhs => rw [G.as_sum]
  rw [map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [aeval_monomial, aeval_monomial, Finsupp.prod, Finsupp.prod, hG.degree_eq_sum_deg_support hd]
  simp_rw [mul_pow]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  ring

def dehomogenize_chart (y : ι → K) (c a : ι) : exists_chart_for_parameter_fiber B y c := ⟨y a / y c, div_coordinate_mem_chart_1 y a c⟩

theorem homogeneous_dehomogenization_formula {y : ι → K} (c : ι) {G : MvPolynomial ι B} {n : ℕ} (hG : G.IsHomogeneous n) :
    ((aeval (dehomogenize_chart (B := B) y c) G : exists_chart_for_parameter_fiber B y c) : K) = (y c)⁻¹ ^ n * aeval y G := by
  have h := MvPolynomial.comp_aeval_apply (f := dehomogenize_chart (B := B) y c) (exists_chart_for_parameter_fiber B y c).val G
  simp only [Subalgebra.coe_val] at h
  rw [h, ← aeval_scaled_algebra_map_of_homogeneous hG]
  congr 2
  funext a
  simp [dehomogenize_chart, div_eq_inv_mul]

def laurent_chart_hom (y : ι → K) (c : ι) : MvPolynomial ι B →ₐ[B] LaurentPolynomial (exists_chart_for_parameter_fiber B y c) :=
  aeval fun a => LaurentPolynomial.C (dehomogenize_chart y c a) * LaurentPolynomial.T 1

theorem laurent_eval_dehomogenize {y : ι → K} (c : ι) {G : MvPolynomial ι B} {n : ℕ} (hG : G.IsHomogeneous n) :
    laurent_chart_hom y c G = LaurentPolynomial.T n * LaurentPolynomial.C (aeval (dehomogenize_chart (B := B) y c) G) := by
  have h : (fun a => LaurentPolynomial.C (dehomogenize_chart (B := B) y c a) * LaurentPolynomial.T 1) =
      fun a => LaurentPolynomial.T 1 * algebraMap (exists_chart_for_parameter_fiber B y c) (LaurentPolynomial (exists_chart_for_parameter_fiber B y c))
        (dehomogenize_chart y c a) := by
    funext a
    rw [mul_comm, LaurentPolynomial.C_eq_algebraMap]
  rw [laurent_chart_hom, h, aeval_scaled_algebra_map_of_homogeneous hG, LaurentPolynomial.T_pow, mul_one,
    show (fun a => algebraMap (exists_chart_for_parameter_fiber B y c) (LaurentPolynomial (exists_chart_for_parameter_fiber B y c)) (dehomogenize_chart y c a)) =
      algebraMap (exists_chart_for_parameter_fiber B y c) (LaurentPolynomial (exists_chart_for_parameter_fiber B y c)) ∘ dehomogenize_chart y c from rfl,
    aeval_algebraMap_apply, LaurentPolynomial.C_eq_algebraMap]

theorem chart_polynomial_eq_zero_of_mem_ker {y : ι → K} (hg : coordinate_tuple_condition_2 B y) (c : ι) {G : MvPolynomial ι B}
    (hG : G ∈ RingHom.ker (aeval (R := B) y)) : laurent_chart_hom y c G = 0 := by
  rw [RingHom.mem_ker] at hG
  rw [← sum_homogeneousComponent G, map_sum]
  refine Finset.sum_eq_zero fun n _ => ?_
  rw [laurent_eval_dehomogenize c (homogeneousComponent_isHomogeneous n G)]
  have h0 : aeval (dehomogenize_chart (B := B) y c) (homogeneousComponent n G) = 0 := by
    apply Subtype.ext
    rw [homogeneous_dehomogenization_formula c (homogeneousComponent_isHomogeneous n G), hg G hG n, mul_zero]
    rfl
  rw [h0, map_zero, mul_zero]

theorem eval_chart_polynomial {y : ι → K} (hy : ∀ a, y a ≠ 0) (c : ι) (G : MvPolynomial ι B) :
    LaurentPolynomial.eval₂ (exists_chart_for_parameter_fiber B y c).val.toRingHom (Units.mk0 (y c) (hy c)) (laurent_chart_hom y c G) = aeval y G := by
  have h : (LaurentPolynomial.eval₂ (exists_chart_for_parameter_fiber B y c).val.toRingHom (Units.mk0 (y c) (hy c))).comp
      (laurent_chart_hom y c).toRingHom = (aeval (R := B) y).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun b => ?_) fun a => ?_
    · simp [laurent_chart_hom, LaurentPolynomial.algebraMap_apply, LaurentPolynomial.eval₂_C]
    · simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, laurent_chart_hom,
        aeval_X, LaurentPolynomial.eval₂_C_mul_T, zpow_one, Units.val_mk0]
      simp [dehomogenize_chart, div_mul_cancel₀ _ (hy c)]
  exact congrArg (fun f => f G) h

def quotient_coordinate {y : ι → K} (hg : coordinate_tuple_condition_2 B y) (c : ι) :
    MvPolynomial ι B ⧸ RingHom.ker (aeval (R := B) y) →ₐ[B] LaurentPolynomial (exists_chart_for_parameter_fiber B y c) :=
  Ideal.Quotient.liftₐ _ (laurent_chart_hom y c) fun _ hG => chart_polynomial_eq_zero_of_mem_ker hg c hG

theorem chart_quotient_map_mk {y : ι → K} (hg : coordinate_tuple_condition_2 B y) (c : ι) (G : MvPolynomial ι B) :
    quotient_coordinate hg c (Ideal.Quotient.mk _ G) = laurent_chart_hom y c G := rfl

theorem chart_quotient_map_injective {y : ι → K} (hy : ∀ a, y a ≠ 0) (hg : coordinate_tuple_condition_2 B y) (c : ι) :
    Function.Injective (quotient_coordinate hg c) := by
  refine (injective_iff_map_eq_zero _).2 fun a ha => ?_
  obtain ⟨G, rfl⟩ := Ideal.Quotient.mk_surjective a
  rw [chart_quotient_map_mk] at ha
  rw [Ideal.Quotient.eq_zero_iff_mem, RingHom.mem_ker, ← eval_chart_polynomial hy c, ha, map_zero]

theorem chart_quotient_algebra {y : ι → K} (hy : ∀ a, y a ≠ 0) (hg : coordinate_tuple_condition_2 B y) (c : ι) :
    letI := (quotient_coordinate hg c).toRingHom.toAlgebra
    IsLocalization.Away (Ideal.Quotient.mk (RingHom.ker (aeval (R := B) y)) (X c))
      (LaurentPolynomial (exists_chart_for_parameter_fiber B y c)) := by
  let := (quotient_coordinate hg c).toRingHom.toAlgebra
  have hX : algebraMap _ (LaurentPolynomial (exists_chart_for_parameter_fiber B y c)) (Ideal.Quotient.mk (RingHom.ker (aeval (R := B) y)) (X c)) =
      LaurentPolynomial.T 1 := by
    change laurent_chart_hom y c (X c) = _
    have h1 : dehomogenize_chart (B := B) y c c = 1 := Subtype.ext (div_self (hy c))
    rw [laurent_chart_hom, aeval_X, h1, map_one, one_mul]
  refine (isLocalization_iff _ _).2 ⟨?_, fun z => ?_, fun {a b} hab => ⟨1, ?_⟩⟩
  · rintro ⟨_, k, rfl⟩
    rw [map_pow, hX]
    exact (LaurentPolynomial.isUnit_T 1).pow k
  · induction z using LaurentPolynomial.induction_on' with
    | add p q hp hq =>
      obtain ⟨⟨a, s⟩, hs⟩ := hp
      obtain ⟨⟨a', s'⟩, hs'⟩ := hq
      refine ⟨⟨a * s' + a' * s, s * s'⟩, ?_⟩
      simp only [Submonoid.coe_mul, map_mul, map_add] at hs hs' ⊢
      rw [← hs, ← hs']
      ring
    | C_mul_T n t =>
      obtain ⟨N, hN⟩ := eventually_mul_pow_mem hy t.2
      obtain ⟨G, hG, h_loc_2815⟩ := cutoff_iff_coeff_degree.1 (hN (N + n.toNat) (by omega))
      refine ⟨⟨Ideal.Quotient.mk _ G, ⟨_, ((N + n.toNat : ℕ) - n).toNat, rfl⟩⟩, ?_⟩
      change _ * algebraMap _ _ (_ ^ _) = laurent_chart_hom y c G
      rw [map_pow, hX, LaurentPolynomial.T_pow, mul_one, laurent_eval_dehomogenize c hG]
      have ht : aeval (dehomogenize_chart (B := B) y c) G = t := by
        apply Subtype.ext
        rw [homogeneous_dehomogenization_formula c hG, h_loc_2815, mul_comm, mul_assoc, inv_pow,
          mul_inv_cancel₀ (pow_ne_zero _ (hy c)), mul_one]
      rw [ht, mul_assoc, ← LaurentPolynomial.T_add, mul_comm]
      congr 2
      omega
  · rw [chart_quotient_map_injective hy hg c hab]

theorem flat_localization_away {y : ι → K} (hy : ∀ a, y a ≠ 0) (hg : coordinate_tuple_condition_2 B y) (c : ι)
    (hs : Algebra.Smooth B (exists_chart_for_parameter_fiber B y c)) :
    Module.Flat B (Localization.Away (Ideal.Quotient.mk (RingHom.ker (aeval (R := B) y)) (X c))) := by
  classical
  let := (quotient_coordinate hg c).toRingHom.toAlgebra
  have := chart_quotient_algebra hy hg c
  have : IsScalarTower B (MvPolynomial ι B ⧸ RingHom.ker (aeval (R := B) y))
      (LaurentPolynomial (exists_chart_for_parameter_fiber B y c)) :=
    IsScalarTower.of_algebraMap_eq fun r => ((quotient_coordinate hg c).commutes r).symm
  have : Module.Flat B (LaurentPolynomial (exists_chart_for_parameter_fiber B y c)) :=
    Module.Flat.of_linearEquiv ((AddMonoidAlgebra.coeffLinearEquiv B).trans (finsuppLequivDFinsupp B))
  exact Module.Flat.of_linearEquiv ((IsLocalization.algEquiv
    (Submonoid.powers (Ideal.Quotient.mk (RingHom.ker (aeval (R := B) y)) (X c)))
    (Localization.Away (Ideal.Quotient.mk (RingHom.ker (aeval (R := B) y)) (X c)))
    (LaurentPolynomial (exists_chart_for_parameter_fiber B y c))).restrictScalars B).toLinearEquiv


theorem exists_uniform_bound_of_smooth_chart (h : curve_open_pair_data.polynomial_tensor_condition_1) [IsNoetherianRing B] [Fintype ι] [LinearOrder ι]
    {y : ι → K} (hy : ∀ a, y a ≠ 0) (hg : coordinate_tuple_condition_2 B y) (hs : ∀ c, Algebra.Smooth B (exists_chart_for_parameter_fiber B y c)) :
    ∃ n₀ : ℕ, ∀ (B' : Type) [CommRing B'] [Algebra B B'] (q m : ℕ), n₀ ≤ m →
      curve_open_pair_data.witt_growth_condition (curve_open_pair_data.tensor_mul_var (RingHom.ker (aeval (R := B) y)) (Unit →₀ B'))
      (curve_open_pair_data.tensor_degree_filtration (RingHom.ker (aeval (R := B) y)) (Unit →₀ B')) q m := by
  obtain ⟨n₀, hn₀⟩ := h B ι (RingHom.ker (aeval (R := B) y))
    (fun G hG m => by
      rw [RingHom.mem_ker] at hG ⊢
      exact hg G hG m)
    fun c => flat_localization_away hy hg c (hs c)
  exact ⟨n₀, fun B' _ _ q m hm => hn₀ B' Unit q m hm⟩

abbrev coordinate_span_1 (y : ι → K) : Submodule B K := LinearMap.range (aeval (R := B) y).toLinearMap

theorem cutoff_submodule_le (y : ι → K) (m : ℕ) : local_sq_error_cutoff_estimate B y m ≤ coordinate_span_1 (B := B) y := by
  intro s hs
  obtain ⟨G, -, rfl⟩ := cutoff_iff_coeff_degree.1 hs
  exact ⟨G, rfl⟩

theorem aeval_mem_ideal_smul_of_homogeneous {y : ι → K} (I : Ideal B) {H : MvPolynomial ι B} {m : ℕ}
    (hH : H.IsHomogeneous m) (hI : ∀ d, H.coeff d ∈ I) : aeval y H ∈ I • local_sq_error_cutoff_estimate B y m := by
  classical
  rw [H.as_sum, map_sum]
  refine Submodule.sum_mem _ fun d hd => ?_
  have h : monomial d (H.coeff d) = H.coeff d • monomial d (1 : B) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [h, map_smul]
  refine Submodule.smul_mem_smul (hI d) (cutoff_iff_coeff_degree.2 ⟨_, isHomogeneous_monomial _ ?_, rfl⟩)
  rw [Finsupp.degree_eq_weight_one]
  exact hH (mem_support_iff.mp hd)

theorem ideal_smul_membership {y : ι → K} (I : Ideal B) {v : K}
    (wed_100 : v ∈ I • coordinate_span_1 (B := B) y) : ∃ H : MvPolynomial ι B, (∀ d, H.coeff d ∈ I) ∧ aeval y H = v := by
  refine Submodule.smul_induction_on wed_100 (fun r hr s hs => ?_) (fun x z hx hz => ?_)
  · obtain ⟨H, rfl⟩ := hs
    refine ⟨C r * H, fun d => ?_, ?_⟩
    · rw [coeff_C_mul]
      exact I.mul_mem_right _ hr
    · rw [map_mul, aeval_C, Algebra.smul_def]
      rfl
  · obtain ⟨H, hH, rfl⟩ := hx
    obtain ⟨H', h_le_7456, rfl⟩ := hz
    exact ⟨H + H', fun d => by simpa using I.add_mem (hH d) (h_le_7456 d), map_add _ _ _⟩

theorem homogeneous_eval_mem {y : ι → K} (hg : coordinate_tuple_condition_2 B y) (I : Ideal B)
    {G : MvPolynomial ι B} {m : ℕ} (hG : G.IsHomogeneous m) (wed_100 : aeval y G ∈ I • coordinate_span_1 (B := B) y) :
    aeval y G ∈ I • local_sq_error_cutoff_estimate B y m := by
  classical
  obtain ⟨H, hH, hHG⟩ := ideal_smul_membership I wed_100
  have h0 := hg (G - H) (by rw [map_sub, hHG, sub_self]) m
  rw [map_sub, homogeneousComponent_eq_self hG, map_sub, sub_eq_zero] at h0
  rw [h0]
  refine aeval_mem_ideal_smul_of_homogeneous I (homogeneousComponent_isHomogeneous m H) fun d => ?_
  rw [coeff_homogeneousComponent]
  split_ifs
  · exact hH d
  · exact I.zero_mem

theorem mul_mem_ideal_smul_graded {y : ι → K} (I : Ideal B) {m n : ℕ} {s w : K} (hs : s ∈ local_sq_error_cutoff_estimate B y n)
    (hw : w ∈ I • local_sq_error_cutoff_estimate B y m) : s * w ∈ I • local_sq_error_cutoff_estimate B y (n + m) := by
  refine Submodule.smul_induction_on hw (fun r hr u hu => ?_) (fun x z hx hz => ?_)
  · rw [mul_smul_comm]
    exact Submodule.smul_mem_smul hr (local_cutoff_mul_mem hs hu)
  · rw [mul_add]
    exact add_mem hx hz

theorem div_pow_mem_ideal_smul_chart {y : ι → K} (I : Ideal B) {n : ℕ} {w : K} (hw : w ∈ I • local_sq_error_cutoff_estimate B y n) (c : ι) :
    w / y c ^ n ∈ I • (exists_chart_for_parameter_fiber B y c).toSubmodule := by
  refine Submodule.smul_induction_on hw (fun r hr u hu => ?_) (fun x z hx hz => ?_)
  · rw [smul_div_assoc]
    exact Submodule.smul_mem_smul hr (normalized_aeval_mem_chart_1 hu c)
  · rw [add_div]
    exact add_mem hx hz

section h_arg_2608

variable (y : ι → K) (I : Ideal B)

def quotient_projection_linear : MvPolynomial ι B →ₗ[B]
    (MvPolynomial ι B ⧸ RingHom.ker (aeval (R := B) y)) ⊗[B] (Unit →₀ B ⧸ I) :=
  (TensorProduct.mk B _ (Unit →₀ B ⧸ I)).flip (Finsupp.single () 1) ∘ₗ
    (Ideal.Quotient.mkₐ B (RingHom.ker (aeval (R := B) y))).toLinearMap

theorem tensor_class_eq (G : MvPolynomial ι B) :
    quotient_projection_linear y I G = Ideal.Quotient.mk _ G ⊗ₜ Finsupp.single () 1 := rfl

theorem tensor_mul_var_class (c : ι) (G : MvPolynomial ι B) :
    curve_open_pair_data.tensor_mul_var _ _ c (quotient_projection_linear y I G) = quotient_projection_linear y I (X c * G) := by
  simp [curve_open_pair_data.tensor_mul_var, tensor_class_eq]

theorem tensor_var_pow_apply (c : ι) (k : ℕ) (G : MvPolynomial ι B) :
    (curve_open_pair_data.tensor_mul_var _ _ c ^ k) (quotient_projection_linear y I G) = quotient_projection_linear y I (X c ^ k * G) := by
  induction k generalizing G with
  | zero => simp
  | succ k ih => rw [pow_succ, Module.End.mul_apply, tensor_mul_var_class, ih, pow_succ, mul_assoc]

theorem list_prod_tensor_mul_var (l : List ι) (G : MvPolynomial ι B) :
    (l.map (curve_open_pair_data.tensor_mul_var _ _)).prod (quotient_projection_linear y I G) = quotient_projection_linear y I ((l.map X).prod * G) := by
  induction l generalizing G with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons, Module.End.mul_apply, ih, tensor_mul_var_class,
      List.map_cons, List.prod_cons, mul_assoc]

theorem prod_tensor_mul_var [LinearOrder ι] (J : Finset ι) (G : MvPolynomial ι B) :
    curve_open_pair_data.finset_endomorphism (curve_open_pair_data.tensor_mul_var _ _) J (quotient_projection_linear y I G) =
      quotient_projection_linear y I ((∏ j ∈ J, X j) * G) := by
  have blo_104 : ((J.sort (· ≤ ·)).map X).prod = ∏ j ∈ J, (X j : MvPolynomial ι B) :=
    ((Finset.sort_perm_toList J _).map X).prod_eq.trans (Finset.prod_map_toList J X)
  rw [curve_open_pair_data.finset_endomorphism, list_prod_tensor_mul_var, blo_104]

theorem quotient_action_prod_variables_pow [LinearOrder ι] (J : Finset ι) (k : ℕ) (G : MvPolynomial ι B) :
    (curve_open_pair_data.finset_endomorphism (curve_open_pair_data.tensor_mul_var _ _) J ^ k) (quotient_projection_linear y I G) =
      quotient_projection_linear y I ((∏ j ∈ J, X j) ^ k * G) := by
  induction k generalizing G with
  | zero => simp
  | succ k ih => rw [pow_succ, Module.End.mul_apply, prod_tensor_mul_var, ih, pow_succ, mul_assoc]

theorem quotient_eval_eq_zero_iff (G : MvPolynomial ι B) :
    quotient_projection_linear y I G = 0 ↔ aeval y G ∈ I • coordinate_span_1 (B := B) y := by
  let A := MvPolynomial ι B ⧸ RingHom.ker (aeval (R := B) y)
  let u : (Unit →₀ B ⧸ I) ≃ₗ[B] B ⧸ I :=
    LinearEquiv.ofLinearMap (Finsupp.lapply ()) (Finsupp.lsingle ()) (by ext; simp) (by ext; simp)
  let e := (LinearEquiv.lTensor A u).trans (tensorQuotEquivQuotSMul A I)
  have he : e (quotient_projection_linear y I G) = Submodule.Quotient.mk (Ideal.Quotient.mk _ G) := by
    have h1 : u (Finsupp.single () 1) = Ideal.Quotient.mk I 1 := by simp [u]
    rw [LinearEquiv.trans_apply, tensor_class_eq, LinearEquiv.lTensor_tmul, h1, tensorQuotEquivQuotSMul_tmul_mk,
      one_smul]
  let κ := (Ideal.kerLiftAlg (aeval (R := B) y)).toLinearMap
  have hr : LinearMap.range κ = coordinate_span_1 (B := B) y := by
    apply le_antisymm
    · rintro _ ⟨a, rfl⟩
      obtain ⟨G, rfl⟩ := Ideal.Quotient.mk_surjective a
      exact ⟨G, rfl⟩
    · rintro _ ⟨G, rfl⟩
      exact ⟨Ideal.Quotient.mk _ G, rfl⟩
  rw [← e.map_eq_zero_iff, he, Submodule.Quotient.mk_eq_zero, ← hr, LinearMap.range_eq_map,
    ← Submodule.map_smul'']
  constructor
  · intro h
    exact Submodule.mem_map_of_mem h
  · rintro ⟨a, ha, hae⟩
    have h2 : Ideal.kerLiftAlg (aeval (R := B) y) a = Ideal.kerLiftAlg (aeval (R := B) y) (Ideal.Quotient.mk _ G) := by
      rw [Ideal.kerLiftAlg_mk]
      exact hae
    rwa [Ideal.kerLiftAlg_injective _ h2] at ha

theorem tensor_class_mem_filtration {G : MvPolynomial ι B} {m : ℕ} (hG : G.IsHomogeneous m) :
    quotient_projection_linear y I G ∈ curve_open_pair_data.tensor_degree_filtration _ _ m :=
  ⟨⟨G, hG⟩ ⊗ₜ Finsupp.single () 1, rfl⟩

theorem tensor_degree_filtration_membership {m : ℕ} {z : _}
    (hz : z ∈ curve_open_pair_data.tensor_degree_filtration (RingHom.ker (aeval (R := B) y)) (Unit →₀ B ⧸ I) m) :
    ∃ G : MvPolynomial ι B, G.IsHomogeneous m ∧ quotient_projection_linear y I G = z := by
  obtain ⟨w, rfl⟩ := hz
  induction w using TensorProduct.inductionOn with
  | tmul g p =>
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (p ())
    have hp : p = r • Finsupp.single () 1 := by
      ext
      simp [← hr, Algebra.smul_def]
    refine ⟨r • (g : MvPolynomial ι B), (homogeneousSubmodule ι B m).smul_mem r g.2, ?_⟩
    rw [hp, LinearMap.rTensor_tmul, tmul_smul, map_smul]
    rfl
  | add x z hx hz =>
    obtain ⟨G, hG, h_ne_zero_1114⟩ := hx
    obtain ⟨G', hG', h_loc_3456⟩ := hz
    exact ⟨G + G', hG.add hG', by rw [map_add, h_ne_zero_1114, h_loc_3456, map_add]⟩

end h_arg_2608

theorem tensor_kernel_growth_of_point_condition [Fintype ι] [LinearOrder ι] {y : ι → K} (hy : ∀ a, y a ≠ 0)
    (hg : coordinate_tuple_condition_2 B y) (I : Ideal B) {m : ℕ}
    (h : curve_open_pair_data.witt_growth_condition (curve_open_pair_data.tensor_mul_var (RingHom.ker (aeval (R := B) y)) (Unit →₀ B ⧸ I))
      (curve_open_pair_data.tensor_degree_filtration (RingHom.ker (aeval (R := B) y)) (Unit →₀ B ⧸ I)) 0 m) : local_ideal_condition_2 B y I m := by
  intro b hb hc
  obtain ⟨G, hG, rfl⟩ := cutoff_iff_coeff_degree.1 hb
  obtain ⟨N', b', -, hb'⟩ := h 0 (fun _ => quotient_projection_linear y I G)
    (fun J _ => by simpa using tensor_class_mem_filtration y I hG) fun J blo_104 => by
      obtain ⟨j, rfl⟩ := Finset.card_eq_one.1 blo_104
      obtain ⟨N, hN⟩ := eventually_mul_pow_mem_ideal_component hy I (hc j)
      refine ⟨N, ?_⟩
      simp only [curve_open_pair_data.finset_operator_sum, Finset.sum_singleton, Finset.filter_singleton, lt_irrefl, ite_false,
        Finset.card_empty, pow_zero, one_smul, Module.End.one_apply]
      rw [quotient_action_prod_variables_pow, quotient_eval_eq_zero_iff, Finset.prod_singleton, map_mul, map_pow, aeval_X]
      have h1 := hN (m + N) (by omega)
      rw [pow_add, ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ (hy j)), mul_comm] at h1
      exact Submodule.smul_mono le_rfl (cutoff_submodule_le y _) h1
  have h0 := hb' ∅ Finset.card_empty
  simp only [curve_open_pair_data.finset_operator_sum, Finset.sum_empty] at h0
  rw [quotient_action_prod_variables_pow, Finset.prod_empty, one_pow, one_mul, quotient_eval_eq_zero_iff] at h0
  exact homogeneous_eval_mem hg I hG h0

theorem exists_pow_mul_chart_difference {y : ι → K} (hy : ∀ a, y a ≠ 0) (I : Ideal B) {m N : ℕ} {t : ι → K}
    (h_loc_2985 : ∀ c c', t c - (y c' / y c) ^ m * t c' ∈ I • (exists_chart_for_parameter_fiber B y c ⊔ exists_chart_for_parameter_fiber B y c').toSubmodule)
    (a a' : ι) :
    ∃ N', (y a * y a') ^ N' * (y a ^ N * (t a' * y a' ^ (m + N)) - y a' ^ N * (t a * y a ^ (m + N))) ∈
      I • coordinate_span_1 (B := B) y := by
  obtain ⟨N₁, h₁⟩ := exists_pow_mul_mem_ideal_chart hy I (h_loc_2985 a a')
  obtain ⟨N₂, h₂⟩ := eventually_mul_pow_mem_ideal_component hy I h₁
  refine ⟨N₁ + N₂, ?_⟩
  have h₃ := Submodule.neg_mem _
    (mul_mem_ideal_smul_graded I (coordinate_pow_mem y a' (N₂ + N)) (h₂ (N₁ + m + N₁ + N₂ + N) (by omega)))
  convert Submodule.smul_mono le_rfl (cutoff_submodule_le y _) h₃ using 1
  have := hy a
  have := hy a'
  rw [div_pow, div_pow]
  field_simp
  ring

theorem chart_polynomial_gluing [LinearOrder ι] {y : ι → K} (I : Ideal B) {N : ℕ} {G : ι → MvPolynomial ι B}
    {z : Finset ι → (MvPolynomial ι B ⧸ RingHom.ker (aeval (R := B) y)) ⊗[B] (Unit →₀ B ⧸ I)}
    (hz : ∀ a, z {a} = quotient_projection_linear y I (G a)) {a a' : ι} (hlt : a < a') :
    curve_open_pair_data.finset_operator_sum (curve_open_pair_data.tensor_mul_var _ _) N z {a, a'} = quotient_projection_linear y I (X a ^ N * G a' - X a' ^ N * G a) := by
  have e₁ : ({a, a'} : Finset ι).erase a = {a'} := Finset.erase_insert (by simpa using hlt.ne)
  have e₂ : ({a, a'} : Finset ι).erase a' = {a} := by
    rw [Finset.pair_comm]
    exact Finset.erase_insert (by simpa using hlt.ne')
  rw [curve_open_pair_data.finset_operator_sum, Finset.sum_pair hlt.ne, e₁, e₂, hz, hz, tensor_var_pow_apply,
    tensor_var_pow_apply, map_sub]
  simp [Finset.filter_insert, Finset.filter_singleton, hlt, hlt.not_gt, sub_eq_add_neg]

theorem tensor_kernel_growth_of_nonzero_coordinates [Fintype ι] [LinearOrder ι] {y : ι → K} (hy : ∀ a, y a ≠ 0)
    (hg : coordinate_tuple_condition_2 B y) (I : Ideal B) {m : ℕ}
    (h : curve_open_pair_data.witt_growth_condition (curve_open_pair_data.tensor_mul_var (RingHom.ker (aeval (R := B) y)) (Unit →₀ B ⧸ I))
      (curve_open_pair_data.tensor_degree_filtration (RingHom.ker (aeval (R := B) y)) (Unit →₀ B ⧸ I)) 1 m) : vanishing_to_order B y I m := by
  classical
  intro t ht h_loc_2985
  obtain ⟨N, hN⟩ : ∃ N, ∀ c, t c * y c ^ (m + N) ∈ local_sq_error_cutoff_estimate B y (m + N) := by
    choose N hN using fun c => eventually_mul_pow_mem hy (ht c)
    exact ⟨∑ c, N c, fun c => hN c _ (le_trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ c)) (Nat.le_add_left _ _))⟩
  choose G hG h_loc_7876 using fun c => cutoff_iff_coeff_degree.1 (hN c)
  let z : Finset ι → _ := fun J => if J.card = 1 then quotient_projection_linear y I (∑ a ∈ J, G a) else 0
  have hz : ∀ a, z {a} = quotient_projection_linear y I (G a) := fun a => by simp [z]
  have h_loc_7251 : ∀ a a', a < a' → ∃ N', (curve_open_pair_data.finset_endomorphism (curve_open_pair_data.tensor_mul_var _ _) {a, a'} ^ N')
      (curve_open_pair_data.finset_operator_sum (curve_open_pair_data.tensor_mul_var _ _) N z {a, a'}) = 0 := by
    intro a a' hlt
    obtain ⟨N', hN'⟩ := exists_pow_mul_chart_difference (N := N) hy I h_loc_2985 a a'
    refine ⟨N', ?_⟩
    rw [chart_polynomial_gluing I hz hlt, quotient_action_prod_variables_pow, quotient_eval_eq_zero_iff]
    simpa [Finset.prod_pair hlt.ne, h_loc_7876] using hN'
  obtain ⟨N', b', h_arg_11333, hb'⟩ := h N z (fun J blo_104 => by
      obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 blo_104
      rw [hz, one_mul]
      exact tensor_class_mem_filtration y I (hG a)) fun J blo_104 => by
    obtain ⟨a, a', eva_108, rfl⟩ := Finset.card_eq_two.1 blo_104
    rcases eva_108.lt_or_gt with hlt | hlt
    · exact h_loc_7251 a a' hlt
    · rw [Finset.pair_comm]
      exact h_loc_7251 a' a hlt
  obtain ⟨G₀, hG₀, h_arg_10598⟩ := tensor_degree_filtration_membership y I
    (by simpa using h_arg_11333 ∅ (by simp))
  refine ⟨aeval y G₀, cutoff_iff_coeff_degree.2 ⟨G₀, hG₀, rfl⟩, fun c => ?_⟩
  have h₁ := hb' {c} (Finset.card_singleton c)
  rw [hz, quotient_action_prod_variables_pow, curve_open_pair_data.finset_operator_sum, Finset.sum_singleton, Finset.erase_singleton, ← h_arg_10598,
    tensor_var_pow_apply] at h₁
  simp only [Finset.filter_singleton, lt_irrefl, ite_false, Finset.card_empty, pow_zero, one_smul,
    Finset.prod_singleton] at h₁
  rw [← sub_eq_zero, ← map_sub, quotient_eval_eq_zero_iff] at h₁
  have hd : (X c ^ N' * G c - X c ^ (N + N') * G₀).IsHomogeneous (m + N + N') := by
    refine IsHomogeneous.sub ?_ ?_
    · convert (isHomogeneous_X_pow c N').mul (hG c) using 1
      ring
    · convert (isHomogeneous_X_pow c (N + N')).mul hG₀ using 1
      ring
  have h₂ := Submodule.neg_mem _ (div_pow_mem_ideal_smul_chart I (homogeneous_eval_mem hg I hd h₁) c)
  convert h₂ using 1
  rw [map_sub, map_mul, map_mul, map_pow, map_pow, aeval_X, h_loc_7876]
  have := hy c
  field_simp
  ring

end w_arith.AbelianHeights_1
