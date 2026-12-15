import P.IsIntegralOfPrimeLocalTests_M07877
import P.WittCoordinateLift_M17593

namespace E291425
open MvPolynomial NumberField Height Filter
noncomputable section

structure UltrafilterSpecialization (U : Ultrafilter ℕ) (Φ : Type) [Field Φ] [Algebra base_field Φ] where
  val : ℕ → Φ → base_field
  add : ∀ a b, ∀ᶠ n in U, val n (a + b) = val n a + val n b
  mul : ∀ a b, ∀ᶠ n in U, val n (a * b) = val n a * val n b
  const : ∀ c, ∀ᶠ n in U, val n (algebraMap base_field Φ c) = c
  field : ∀ G : Finset Φ, ∃ K : Subfield base_field, NumberField K ∧ ∀ u ∈ G, ∀ᶠ n in U, val n u ∈ K

open Classical in
def exists_prime_le_of_derivative_det_not_mem (K : Subfield base_field) (c : base_field) : K := if h : c ∈ K then ⟨c, h⟩ else 0

theorem coe_descend_eq {K : Subfield base_field} {c : base_field} (h : c ∈ K) : (exists_prime_le_of_derivative_det_not_mem K c : base_field) = c := by simp [exists_prime_le_of_derivative_det_not_mem, h]
@[simp] theorem descend_bounded_ideal_relation_apply {K : Subfield base_field} (c : K) : exists_prime_le_of_derivative_det_not_mem K c = c := by simp [exists_prime_le_of_derivative_det_not_mem]
theorem exi_120 (s : Finset base_field) : ∃ K : Subfield base_field, NumberField K ∧ ∀ c ∈ s, c ∈ K := by
  have : Algebra.IsAlgebraic ℚ base_field := AlgebraicClosure.isAlgebraic ℚ
  have h : FiniteDimensional ℚ (IntermediateField.adjoin ℚ (s : Set base_field)) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  exact ⟨(IntermediateField.adjoin ℚ (s : Set base_field)).toSubfield, { to_finiteDimensional := h },
    fun c hc => IntermediateField.subset_adjoin ℚ (s : Set base_field) hc⟩
theorem number_field_sup (K K' : Subfield base_field) [NumberField K] [NumberField K'] : NumberField ↥(K ⊔ K') := by
  let E : IntermediateField ℚ base_field := K.toIntermediateField fun q => SubfieldClass.ratCast_mem K q
  let E' : IntermediateField ℚ base_field := K'.toIntermediateField fun q => SubfieldClass.ratCast_mem K' q
  have h1 : FiniteDimensional ℚ E := NumberField.to_finiteDimensional (K := K)
  have h2 : FiniteDimensional ℚ E' := NumberField.to_finiteDimensional (K := K')
  have h : FiniteDimensional ℚ ↥(E ⊔ E') := IntermediateField.finiteDimensional_sup E E'
  have e : (E ⊔ E').toSubfield = K ⊔ K' := IntermediateField.sup_toSubfield E E'
  rw [← e]
  exact { to_finiteDimensional := h }
theorem exists_common_number_field {σ : Type} (K : Subfield base_field) (A : MvPolynomial σ base_field) (h : ∀ α, A.coeff α ∈ K) :
    ∃ A' : MvPolynomial σ K, map K.subtype A' = A ∧ ∀ m, A.IsHomogeneous m → A'.IsHomogeneous m := by
  obtain ⟨A', hA'⟩ : ∃ A' : MvPolynomial σ K, map K.subtype A' = A := by
    refine ⟨∑ α ∈ A.support, monomial α (exists_prime_le_of_derivative_det_not_mem K (A.coeff α)), ?_⟩
    rw [map_sum]
    conv_rhs => rw [A.as_sum]
    exact Finset.sum_congr rfl fun α _ => by rw [map_monomial, Subfield.coe_subtype, coe_descend_eq (h α)]
  refine ⟨A', hA', fun m hm d hd => hm ?_⟩
  rw [← hA', coeff_map]
  exact (map_ne_zero K.subtype).2 hd

abbrev coordinate_subspace_1 (U : Ultrafilter ℕ) : Type := Germ (U : Filter ℕ) base_field

instance ultrafilter_coordinate_algebra (U : Ultrafilter ℕ) : Algebra base_field (coordinate_subspace_1 U) where
  algebraMap := (Germ.coeRingHom (U : Filter ℕ)).comp (Pi.constRingHom ℕ base_field)
  commutes' _ _ := mul_comm _ _
  smul_def' _ x := Germ.inductionOn x fun _ => rfl

theorem directional_polynomial_evaluation (U : Ultrafilter ℕ) {ι : Type} (w : ℕ → ι → base_field) (A : MvPolynomial ι base_field) :
    aeval (fun i => ((fun n => w n i : ℕ → base_field) : coordinate_subspace_1 U)) A = ((fun n => eval (w n) A : ℕ → base_field) : coordinate_subspace_1 U) := by
  induction A using MvPolynomial.induction_on with
  | C c => simp only [aeval_C, eval_C]; rfl
  | add p q hp hq => simp only [map_add, hp, hq]; rfl
  | mul_X p i hp => simp only [map_mul, hp, aeval_X, eval_X]; rfl

theorem eval_smul_homogeneous_1 {ι : Type} {A : MvPolynomial ι base_field} {m : ℕ} (h : A.IsHomogeneous m) (c : base_field)
    (y : ι → base_field) : eval (fun i => c * y i) A = c ^ m * eval y A := aeval_smul_of_homogeneous_3 h c y

theorem simple_pole_generator_criterion {L κ : Type} [Field L] [Algebra base_field L] {F : IntermediateField base_field L} (y : κ → F)
    (h : F ≤ IntermediateField.adjoin base_field (Set.range fun i => (y i : L))) :
    IntermediateField.adjoin base_field (Set.range y) = ⊤ := by
  refine eq_top_iff.2 fun u _ => ?_
  have e := IntermediateField.adjoin_map base_field (Set.range y) F.val
  rw [← Set.range_comp] at e
  obtain ⟨v, wed_100, e2⟩ := (e.ge (h u.2) : (u : L) ∈ (IntermediateField.adjoin base_field (Set.range y)).map F.val)
  exact (Subtype.ext e2 : v = u) ▸ wed_100

namespace UltrafilterSpecialization
variable {U : Ultrafilter ℕ} {Φ : Type} [Field Φ] [Algebra base_field Φ] (σ : UltrafilterSpecialization U Φ)

theorem val_100 : ∀ᶠ n in U, σ.val n 1 = 1 := by simpa using σ.const 1
theorem place_val_zero : ∀ᶠ n in U, σ.val n 0 = 0 := by simpa using σ.const 0

def coordinate_algebra_hom : Φ →ₐ[base_field] coordinate_subspace_1 U where
  toFun u := ((fun n => σ.val n u : ℕ → base_field) : coordinate_subspace_1 U)
  map_one' := Germ.coe_eq.2 σ.val_100
  map_mul' a b := Germ.coe_eq.2 (σ.mul a b)
  map_zero' := Germ.coe_eq.2 σ.place_val_zero
  map_add' a b := Germ.coe_eq.2 (σ.add a b)
  commutes' c := Germ.coe_eq.2 (σ.const c)

theorem val_flip_signs (a : Φ) : ∀ᶠ n in U, σ.val n (-a) = -σ.val n a := Germ.coe_eq.1 (map_neg σ.coordinate_algebra_hom a)
theorem map_inv_of_mem (a : Φ) : ∀ᶠ n in U, σ.val n a⁻¹ = (σ.val n a)⁻¹ := Germ.coe_eq.1 (map_inv₀ σ.coordinate_algebra_hom a)
theorem valuation_bound_of_curve_expansion (a : Φ) (i : ℕ) : ∀ᶠ n in U, σ.val n (a ^ i) = σ.val n a ^ i :=
  Germ.coe_eq.1 (map_pow σ.coordinate_algebra_hom a i)
theorem place_val_linear_combination {ι : Type} (s : Finset ι) (a : ι → Φ) :
    ∀ᶠ n in U, σ.val n (∑ i ∈ s, a i) = ∑ i ∈ s, σ.val n (a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using σ.place_val_zero
  | insert i s hi ih =>
    filter_upwards [ih, σ.add (a i) (∑ i ∈ s, a i)] with n h1 h2
    rw [Finset.sum_insert hi, Finset.sum_insert hi, h2, h1]
theorem valuation_of_unit_differences (t : Φ) (p : Polynomial base_field) :
    ∀ᶠ n in U, σ.val n (Polynomial.aeval t p) = p.eval (σ.val n t) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    filter_upwards [hp, hq, σ.add (Polynomial.aeval t p) (Polynomial.aeval t q)] with n h1 h2 h3
    rw [map_add, h3, h1, h2, Polynomial.eval_add]
  | monomial i c =>
    filter_upwards [σ.mul (algebraMap base_field Φ c) (t ^ i), σ.const c, σ.valuation_bound_of_curve_expansion t i] with n h1 h2 h3
    rw [Polynomial.aeval_monomial, h1, h2, h3, Polynomial.eval_monomial]

def exists_padic_embedding_norm_ge (K : Subfield base_field) : Subfield Φ where
  carrier := {u | ∀ᶠ n in U, σ.val n u ∈ K}
  mul_mem' {a b} ha hb := by
    filter_upwards [ha, hb, σ.mul a b] with n h1 h2 h3 using h3 ▸ mul_mem h1 h2
  one_mem' := σ.val_100.mono fun n h => h ▸ one_mem K
  add_mem' {a b} ha hb := by
    filter_upwards [ha, hb, σ.add a b] with n h1 h2 h3 using h3 ▸ add_mem h1 h2
  zero_mem' := σ.place_val_zero.mono fun n h => h ▸ zero_mem K
  neg_mem' {a} ha := by
    filter_upwards [ha, σ.val_flip_signs a] with n h1 h2 using h2 ▸ neg_mem h1
  inv_mem' a ha := by
    filter_upwards [ha, σ.map_inv_of_mem a] with n h1 h2 using h2 ▸ inv_mem h1

def is_term_eval_section (K : Subfield base_field) (n : ℕ) (u : Φ) : K := exists_prime_le_of_derivative_det_not_mem K (σ.val n u)

def graded_pair_condition {ι : Type} (y : ι → Φ) (z : ℕ → ι → base_field) : Prop :=
  ∀ᶠ n in U, ∃ c : base_field, c ≠ 0 ∧ ∀ i, z n i = c * σ.val n (y i)

theorem algebra_map_mem_iff {K : Subfield base_field} {c : base_field} : algebraMap base_field Φ c ∈ σ.exists_padic_embedding_norm_ge K ↔ c ∈ K := by
  refine ⟨fun h => ?_, fun h => (σ.const c).mono fun n e => by rw [e]; exact h⟩
  obtain ⟨n, h1, h2⟩ := (Eventually.and h (σ.const c)).exists
  exact h2 ▸ h1
theorem specialization_bound_of_alg_size {u : Φ} (hu : u ≠ 0) : ∀ᶠ n in U, σ.val n u ≠ 0 :=
  Ultrafilter.eventually_not.2 fun h => (map_ne_zero σ.coordinate_algebra_hom).2 hu (Germ.coe_eq.2 h)
theorem place_aeval {ι : Type} (y : ι → Φ) (A : MvPolynomial ι base_field) :
    ∀ᶠ n in U, σ.val n (aeval y A) = eval (fun i => σ.val n (y i)) A :=
  Germ.coe_eq.1 ((comp_aeval_apply y σ.coordinate_algebra_hom A).trans (directional_polynomial_evaluation U (fun n i => σ.val n (y i)) A))
theorem witt_constraint_polynomials {ι : Type} [Finite ι] (y : ι → Φ) :
    ∀ᶠ n in U, ∀ A : MvPolynomial ι base_field, aeval y A = 0 → eval (fun i => σ.val n (y i)) A = 0 := by
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian (RingHom.ker (aeval y : MvPolynomial ι base_field →ₐ[base_field] Φ))
  filter_upwards [(eventually_all_finset s).2 fun A _ => σ.place_aeval y A, σ.place_val_zero] with n h1 h2 A hA
  refine (Submodule.span_le (p := RingHom.ker (eval fun i => σ.val n (y i)))).2 (fun B hB => ?_) (hs.ge hA)
  have h3 : aeval y B = 0 := hs.le (Submodule.subset_span hB)
  have h4 := h1 B hB
  rw [h3, h2] at h4
  exact h4.symm
theorem section_aeval_map {K : Subfield base_field} {ι : Type} (y : ι → Φ) (hy : ∀ i, y i ∈ σ.exists_padic_embedding_norm_ge K) (A : MvPolynomial ι K) :
    ∀ᶠ n in U, σ.is_term_eval_section K n (aeval y (map K.subtype A)) = eval (fun i => σ.is_term_eval_section K n (y i)) A := by
  have key : ∀ᶠ n in U, eval (fun i => σ.val n (y i)) (map K.subtype A) =
      K.subtype (eval (fun i => σ.is_term_eval_section K n (y i)) A) := by
    induction A using MvPolynomial.induction_on with
    | C c => exact Eventually.of_forall fun n => by simp
    | add p q hp hq =>
      filter_upwards [hp, hq] with n h1 h2
      simp only [map_add, h1, h2]
    | mul_X p i hp =>
      filter_upwards [hp, hy i] with n h1 h2
      simp only [map_mul, h1, map_X, eval_X]
      rw [Subfield.coe_subtype, is_term_eval_section, coe_descend_eq h2]
  filter_upwards [key, σ.place_aeval y (map K.subtype A)] with n h1 h2
  rw [is_term_eval_section, h2, h1]
  exact descend_bounded_ideal_relation_apply _
theorem order_and_coeff_of_eval_ne_zero {K : Subfield base_field} {ι : Type} (y : ι → Φ) (hy : ∀ i, y i ∈ σ.exists_padic_embedding_norm_ge K) (A : MvPolynomial ι ℤ) :
    ∀ᶠ n in U, σ.is_term_eval_section K n (aeval y A) = aeval (fun i => σ.is_term_eval_section K n (y i)) A := by
  have h := σ.section_aeval_map y hy (map (algebraMap ℤ K) A)
  rw [MvPolynomial.map_map, RingHom.ext_int (K.subtype.comp (algebraMap ℤ K)) (algebraMap ℤ base_field), aeval_map_algebraMap] at h
  exact h.mono fun n e => by rw [e, eval_map, aeval_def]
theorem section_aeval_eq_eval {K : Subfield base_field} {ι : Type} (y : ι → Φ) (hy : ∀ i, y i ∈ σ.exists_padic_embedding_norm_ge K) (A : MvPolynomial ι K) :
    ∀ᶠ n in U, σ.is_term_eval_section K n (aeval y (map K.subtype A)) = eval (fun i => σ.is_term_eval_section K n (y i)) A := σ.section_aeval_map y hy A
theorem graded_pair_condition.fourier_expansion_linear_relation {σ : UltrafilterSpecialization U Φ} {ι : Type} {y : ι → Φ} {z : ℕ → ι → base_field} (h : σ.graded_pair_condition y z)
    {A : MvPolynomial ι base_field} {r : ℕ} (hA : A.IsHomogeneous r) : aeval y A = 0 ↔ ∀ᶠ n in U, eval (z n) A = 0 := by
  have key : ∀ᶠ n in U, (eval (z n) A = 0 ↔ σ.val n (aeval y A) = 0) := by
    filter_upwards [h, σ.place_aeval y A] with n ⟨c, hc, e⟩ h2
    rw [show z n = fun i => c * σ.val n (y i) from funext e, eval_smul_homogeneous_1 hA, h2, mul_eq_zero,
      or_iff_right (pow_ne_zero _ hc)]
  refine ⟨fun h0 => ?_, fun h0 => ?_⟩
  · rw [h0] at key
    filter_upwards [key, σ.place_val_zero] with n h1 h2 using h1.2 h2
  · by_contra eva_108
    obtain ⟨n, h1, h2, h3⟩ := (key.and (h0.and (σ.specialization_bound_of_alg_size eva_108))).exists
    exact h3 (h1.1 h2)
theorem tendsto_section_log_height {t : Φ} (ht : Transcendental base_field t) (K : Subfield base_field) [NumberField K] (hK : t ∈ σ.exists_padic_embedding_norm_ge K) :
    Tendsto (fun n => logHeight₁ (σ.is_term_eval_section K n t)) U atTop := by
  refine tendsto_atTop.2 fun B => ?_
  have hfin : {x : K | logHeight₁ x ≤ B}.Finite := Northcott.finite_le B
  have h1 : ∀ c : K, ∀ᶠ n in U, σ.is_term_eval_section K n t ≠ c := fun c => by
    have h0 : t + -algebraMap base_field Φ c ≠ 0 := fun e =>
      ht (by rw [add_neg_eq_zero.1 e]; exact isAlgebraic_algebraMap _)
    filter_upwards [hK, σ.specialization_bound_of_alg_size h0, σ.add t (-algebraMap base_field Φ c), σ.val_flip_signs (algebraMap base_field Φ c),
      σ.const c] with n a1 a2 a3 le_one_sub_inv_mul iterate_two_pow_le_ack e
    rw [a3, le_one_sub_inv_mul, iterate_two_pow_le_ack, ← e, is_term_eval_section, coe_descend_eq a1, add_neg_cancel] at a2
    exact a2 rfl
  filter_upwards [(eventually_all_finite hfin).2 fun c _ => h1 c] with n hn
  by_contra hlt
  exact hn _ (not_le.1 hlt).le rfl
theorem prime_parameter_growth_bound [IsCurveFunctionField base_field Φ] {t : Φ} (ht : Transcendental base_field t) (u : Φ) : ∃ (c : ℝ) (G : Finset Φ),
    ∀ (K : Subfield base_field) [NumberField K], (∀ g ∈ G, g ∈ σ.exists_padic_embedding_norm_ge K) →
      ∀ᶠ n in U, logHeight₁ (σ.is_term_eval_section K n u) ≤ c * logHeight₁ (σ.is_term_eval_section K n t) := by
  classical
  have := finite_dimensional_over_transcendental ht
  obtain ⟨g, hg, hgu⟩ : IsAlgebraic (Algebra.adjoin base_field {t}) u :=
    IntermediateField.isAlgebraic_adjoin_iff.1 (IsAlgebraic.of_finite _ u)
  have hex : ∀ i : Fin (g.natDegree + 1), ∃ p : Polynomial base_field, Polynomial.aeval t p = (g.coeff i : Φ) :=
    fun i => (Algebra.adjoin_singleton_eq_range_aeval base_field t).le (g.coeff i).2
  choose p hp using hex
  have hrel : ∑ i, Polynomial.aeval t (p i) * u ^ (i : ℕ) = 0 := by
    rw [Polynomial.aeval_eq_sum_range, Finset.sum_range] at hgu
    rw [← hgu]
    exact Finset.sum_congr rfl fun i _ => by rw [hp]; rfl
  have hlast : Polynomial.aeval t (p (Fin.last _)) ≠ 0 := by
    rw [hp]
    exact fun e => Polynomial.leadingCoeff_ne_zero.2 hg (Subtype.ext e)
  generalize g.natDegree = d at p hrel hlast
  refine ⟨∑ i, (((p i).natDegree : ℝ) + (p (Fin.last d)).natDegree) + 1, insert t (insert u
    ((Finset.univ.biUnion fun i => (p i).coeffs).image (algebraMap base_field Φ))), fun K _ hG => ?_⟩
  have backward_orbit_weight_2 := hG t (Finset.mem_insert_self _ _)
  have h_loc_12531 := hG u (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have hex : ∀ i, ∃ q : Polynomial K, q.map K.subtype = p i := fun i => by
    refine (Polynomial.mem_lifts _).1 ((Polynomial.lifts_iff_coeff_lifts _).2 fun j => ?_)
    by_cases h0 : (p i).coeff j = 0
    · exact ⟨0, by rw [h0, map_zero]⟩
    · exact ⟨⟨_, σ.algebra_map_mem_iff.1 (hG _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem _ (Finset.mem_biUnion.2
          ⟨i, Finset.mem_univ _, Polynomial.coeff_mem_coeffs h0⟩)))))⟩, rfl⟩
  choose q hq using hex
  have exists_weighted_homogeneous_monic_relation : ∀ i, (q i).natDegree = (p i).natDegree := fun i => by
    rw [← hq i, Polynomial.natDegree_map]
  choose C hC using fun i => weierstrass_evaluation_height_bound (q i)
  obtain ⟨C0, analytic_geometry⟩ := log_height_root_le_2 (K := K) (n := d)
  filter_upwards [backward_orbit_weight_2, h_loc_12531, eventually_all.2 fun i => σ.valuation_of_unit_differences t (p i), σ.specialization_bound_of_alg_size hlast,
    σ.place_val_linear_combination Finset.univ fun i => Polynomial.aeval t (p i) * u ^ (i : ℕ), σ.place_val_zero,
    eventually_all.2 fun i : Fin (d + 1) => σ.mul (Polynomial.aeval t (p i)) (u ^ (i : ℕ)),
    eventually_all.2 fun i : Fin (d + 1) => σ.valuation_bound_of_curve_expansion u i,
    (σ.tendsto_section_log_height ht K backward_orbit_weight_2).eventually_ge_atTop (∑ i, (C i + C (Fin.last d)) + C0)]
    with n a1 a2 a3 le_one_sub_inv_mul iterate_two_pow_le_ack iterate_ack_le_higher_ack a7 iterate_ack_six_le_ack_eight hierarchy_le_of_domain_vector
  have evr_100 : ∀ i, K.subtype ((q i).eval (σ.is_term_eval_section K n t)) = σ.val n (Polynomial.aeval t (p i)) := fun i => by
    rw [a3 i, ← hq i, ← coe_descend_eq a1]
    exact (Polynomial.eval_map_apply K.subtype _).symm
  have blm_100 : (q (Fin.last d)).eval (σ.is_term_eval_section K n t) ≠ 0 := fun e => le_one_sub_inv_mul (by rw [← evr_100, e, map_zero])
  have def_100 := analytic_geometry (fun i => (q i).eval (σ.is_term_eval_section K n t)) (σ.is_term_eval_section K n u) (fun e => blm_100 (congrFun e _))
    (K.subtype.injective (by
      rw [hrel, iterate_ack_le_higher_ack] at iterate_two_pow_le_ack
      rw [map_zero, map_sum, iterate_two_pow_le_ack]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, map_pow, evr_100, a7, iterate_ack_six_le_ack_eight, Subfield.coe_subtype, is_term_eval_section, coe_descend_eq a2]))
  have par_102 := (log_height_le_sum_log_height_ratios (fun i => (q i).eval (σ.is_term_eval_section K n t)) blm_100).trans (Finset.sum_le_sum
    (g := fun i => (((p i).natDegree : ℝ) + (p (Fin.last d)).natDegree) * logHeight₁ (σ.is_term_eval_section K n t) +
      (C i + C (Fin.last d))) fun i _ => by
    have c1 := hC i (σ.is_term_eval_section K n t)
    have c2 := hC (Fin.last d) (σ.is_term_eval_section K n t)
    have curve_point_vanishing_of_fiber_hypotheses := logHeight₁_mul_le ((q i).eval (σ.is_term_eval_section K n t)) ((q (Fin.last d)).eval (σ.is_term_eval_section K n t))⁻¹
    rw [logHeight₁_inv, ← div_eq_mul_inv] at curve_point_vanishing_of_fiber_hypotheses
    rw [exists_weighted_homogeneous_monic_relation] at c1 c2
    linarith)
  rw [Finset.sum_add_distrib, ← Finset.sum_mul] at par_102
  linarith
end UltrafilterSpecialization

theorem singleton_condition_of_etale_chart {A : GeneratedDegreeBound base_field 2} (hA : CommonFormallyEtaleHypersurfaceChart A) : trdeg_le_one_of_normalized_common_zero {A} := by
  intro L _ _ y b hb h
  by_contra hlt
  let y' : Fin 2 → IntermediateField.adjoin base_field (Set.range y) := fun j =>
    ⟨y (b.succAbove j), IntermediateField.subset_adjoin _ _ ⟨_, rfl⟩⟩
  have htop : IntermediateField.adjoin base_field (Set.range y') = ⊤ := by
    refine simple_pole_generator_criterion y' (IntermediateField.adjoin_le_iff.2 ?_)
    rintro _ ⟨i, rfl⟩
    rcases Fin.eq_self_or_eq_succAbove b i with rfl | ⟨j, rfl⟩
    · rw [hb]; exact one_mem _
    · exact IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩
  have : Algebra.IsAlgebraic (Algebra.adjoin base_field (Set.range y')) (IntermediateField.adjoin base_field (Set.range y)) :=
    ⟨fun u => IntermediateField.isAlgebraic_adjoin_iff.1
      (isAlgebraic_algebraMap (⟨u, htop.ge trivial⟩ : IntermediateField.adjoin base_field (Set.range y')))⟩
  have : FaithfulSMul base_field (IntermediateField.adjoin base_field (Set.range y)) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (RingHom.injective _)
  have hind : AlgebraicIndependent base_field fun j => y (b.succAbove j) :=
    (Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite base_field y' (by
      rw [Cardinal.mk_fin]
      exact Cardinal.two_le_iff_one_lt.2 (not_le.1 hlt))).1.map' (f := IntermediateField.val _)
      Subtype.val_injective
  let r : Fin 3 → MvPolynomial (Fin 2) base_field := Fin.insertNth b 1 X
  have hr : ∀ (M : Type) [Field M] [Algebra base_field M] (x : Fin 3 → M), x b = 1 →
      aeval (fun j => x (b.succAbove j)) (aeval r A) = aeval x A := fun M _ _ x hx => by
    have e : (fun i => aeval (fun j => x (b.succAbove j)) (r i)) = x := funext fun i => by
      rcases Fin.eq_self_or_eq_succAbove b i with rfl | ⟨j, rfl⟩
      · simp [r, hx]
      · simp [r]
    rw [comp_aeval_apply, e]
  have h0 : aeval r A = 0 := algebraicIndependent_iff.1 hind _ ((hr L y hb).trans (h A rfl))
  refine mul_ne_zero hA.1 (X_ne_zero b) (MvPolynomial.funext fun x => ?_)
  rw [map_mul, eval_X, map_zero, mul_eq_zero, or_iff_not_imp_right]
  intro hx
  have h1 := hr base_field (fun i => (x b)⁻¹ * x i) (inv_mul_cancel₀ hx)
  rw [h0, map_zero] at h1
  exact (mul_eq_zero.1 (h1.trans (eval_smul_homogeneous_1 hA.2 _ x)).symm).resolve_left (pow_ne_zero _ (inv_ne_zero hx))

theorem ultrafilter_adjoin_subfield_descent (U : Ultrafilter ℕ) (K : Subfield base_field) [NumberField K] {ι : Type} (w : ℕ → ι → base_field)
    (hw : ∀ n i, w n i ∈ K) (g : coordinate_subspace_1 U)
    (hg : g ∈ IntermediateField.adjoin base_field (Set.range fun i => ((fun n => w n i : ℕ → base_field) : coordinate_subspace_1 U))) :
    ∃ (K' : Subfield base_field) (f : ℕ → base_field), NumberField K' ∧ (f : coordinate_subspace_1 U) = g ∧ ∀ n, f n ∈ K' := by
  induction hg using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact ⟨K, _, inferInstance, rfl, fun n => hw n i⟩
  | algebraMap c =>
    obtain ⟨K', h1, h2⟩ := exi_120 {c}
    exact ⟨K', fun _ => c, h1, rfl, fun _ => h2 c (Finset.mem_singleton_self c)⟩
  | add x y _ _ hx hy =>
    obtain ⟨K1, f1, _, rfl, h1⟩ := hx
    obtain ⟨K2, f2, _, rfl, h2⟩ := hy
    exact ⟨K1 ⊔ K2, f1 + f2, number_field_sup K1 K2, rfl, fun n =>
      add_mem (le_sup_left (a := K1) (h1 n)) (le_sup_right (b := K2) (h2 n))⟩
  | inv x _ hx =>
    obtain ⟨K1, f1, h0, rfl, h1⟩ := hx
    exact ⟨K1, f1⁻¹, h0, rfl, fun n => inv_mem (h1 n)⟩
  | mul x y _ _ hx hy =>
    obtain ⟨K1, f1, _, rfl, h1⟩ := hx
    obtain ⟨K2, f2, _, rfl, h2⟩ := hy
    exact ⟨K1 ⊔ K2, f1 * f2, number_field_sup K1 K2, rfl, fun n =>
      mul_mem (le_sup_left (a := K1) (h1 n)) (le_sup_right (b := K2) (h2 n))⟩

theorem projective_sequence_ultrafilter_bound {N : ℕ} (U : Ultrafilter ℕ) (K : Subfield base_field) [NumberField K] (z : ℕ → Fin (N + 1) → base_field)
    (hK : ∀ n i, z n i ∈ K) (hz : ∀ p : Fin (N + 1) → base_field, ∀ᶠ n in U, ∀ c : base_field, z n ≠ c • p)
    (W : Set (GeneratedDegreeBound base_field N)) (hW : polynomial_family_admissible W) (hd : trdeg_le_one_of_normalized_common_zero W) (h : ∀ᶠ n in U, ∀ A ∈ W, eval (z n) A = 0) :
    ∃ (P : WittCoordinateLift base_field N) (σ : UltrafilterSpecialization U P.Φ), σ.graded_pair_condition P.y z := by
  classical
  obtain ⟨b, hb⟩ : ∃ b, ∀ᶠ n in U, z n b ≠ 0 := by
    by_contra hcon
    have h1 : ∀ b, ∀ᶠ n in U, z n b = 0 := fun b =>
      (Ultrafilter.eventually_not.2 fun h => hcon ⟨b, h⟩).mono fun n h => not_not.1 h
    obtain ⟨n, h2, h3⟩ := ((eventually_all.2 h1).and (hz 0)).exists
    exact h3 0 (funext fun i => by simpa using h2 i)
  let w : ℕ → Fin (N + 1) → base_field := fun n i => (z n b)⁻¹ * z n i
  let Y : Fin (N + 1) → coordinate_subspace_1 U := fun i => ((fun n => w n i : ℕ → base_field) : coordinate_subspace_1 U)
  have hY : Y b = 1 := Germ.coe_eq.2 (hb.mono fun n h => inv_mul_cancel₀ h)
  let Φ := IntermediateField.adjoin base_field (Set.range Y)
  let y : Fin (N + 1) → Φ := fun i => ⟨Y i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩
  have htop : IntermediateField.adjoin base_field (Set.range y) = ⊤ := simple_pole_generator_criterion y le_rfl
  have trace_bound_of_entry_bounds : Algebra.trdeg base_field Φ ≤ 1 := hd (coordinate_subspace_1 U) Y b hY fun A hA => by
    obtain ⟨m, hm⟩ := hW A hA
    refine (directional_polynomial_evaluation U w A).trans (Germ.coe_eq.2 (h.mono fun n hn => ?_))
    exact (eval_smul_homogeneous_1 hm _ _).trans (by rw [hn A hA, mul_zero])
  obtain ⟨i0, mul_vec_mem_kernel⟩ : ∃ i, Transcendental base_field (y i) := by
    by_contra hcon
    have h1 : ∀ i, ∃ c : base_field, ∀ᶠ n in U, w n i = c := fun i => by
      by_contra h2
      exact hcon ⟨i, transcendental_alg_equiv_iff.2 fun c e => h2 ⟨c, Germ.coe_eq.1 (congrArg Subtype.val e)⟩⟩
    choose p hp using h1
    obtain ⟨n, h2, h3, h4⟩ := ((eventually_all.2 hp).and ((hz p).and hb)).exists
    exact h3 (z n b) (funext fun i => by
      rw [Pi.smul_apply, ← h2 i, smul_eq_mul, mul_inv_cancel_left₀ h4])
  have : IsCurveFunctionField base_field Φ := is_curve_function_field_of_transcendental y htop trace_bound_of_entry_bounds mul_vec_mem_kernel
  choose K' f hK' hf hfK using fun u : Φ =>
    ultrafilter_adjoin_subfield_descent U K w (fun n i => mul_mem (inv_mem (hK n b)) (hK n i)) u.1 u.2
  refine ⟨⟨Φ, y, b, Subtype.ext hY, htop⟩, ⟨fun n u => f u n, fun u v => ?_, fun u v => ?_, fun c => ?_,
    fun G => ?_⟩, ?_⟩
  · exact Germ.coe_eq.1 ((hf (u + v)).trans (congrArg₂ (· + ·) (hf u).symm (hf v).symm))
  · exact Germ.coe_eq.1 ((hf (u * v)).trans (congrArg₂ (· * ·) (hf u).symm (hf v).symm))
  · exact Germ.coe_eq.1 (hf (algebraMap base_field Φ c))
  · induction G using Finset.induction_on with
    | empty => exact ⟨K, inferInstance, fun u hu => absurd hu (Finset.notMem_empty u)⟩
    | insert u G _ ih =>
      obtain ⟨K1, _, h1⟩ := ih
      have := hK' u
      refine ⟨K' u ⊔ K1, number_field_sup _ _, fun v wed_100 => ?_⟩
      rcases Finset.mem_insert.1 wed_100 with rfl | wed_100
      · exact Eventually.of_forall fun n => le_sup_left (a := K' v) (hfK v n)
      · exact (h1 v wed_100).mono fun n hn => le_sup_right (b := K1) hn
  · filter_upwards [hb, eventually_all.2 fun i => Germ.coe_eq.1 (hf (y i))] with n h1 h2
    refine ⟨z n b, h1, fun i => ?_⟩
    have h3 : f (y i) n = (z n b)⁻¹ * z n i := h2 i
    show z n i = z n b * f (y i) n
    rw [h3, mul_inv_cancel_left₀ h1]

theorem specialization_comparison {N : ℕ} {U : Ultrafilter ℕ} (f : DifferentialLieComparison base_field N) {P' P : WittCoordinateLift base_field N} (σ' : UltrafilterSpecialization U P'.Φ) (σ : UltrafilterSpecialization U P.Φ)
    {z' z : ℕ → Fin (N + 1) → base_field} (h' : σ'.graded_pair_condition P'.y z') (h : σ.graded_pair_condition P.y z)
    (hz : ∀ᶠ n in U, z n = f.cont_diff_at_complex_linear_apply (z' n)) : Nonempty (Over f P' P) := by
  have key : ∀ᶠ n in U, σ'.val n (f.cont_diff_at_complex_linear_apply P'.y P.b) ≠ 0 ∧
      ∀ i, σ.val n (P.y i) * σ'.val n (f.cont_diff_at_complex_linear_apply P'.y P.b) = σ'.val n (f.cont_diff_at_complex_linear_apply P'.y i) := by
    filter_upwards [h', h, hz, σ.val_100, eventually_all.2 fun i => σ'.place_aeval P'.y (f.F i)]
      with n ⟨c', hc', e'⟩ ⟨c, hc, e⟩ a1 a2 a3
    have evr_100 : ∀ i, c * σ.val n (P.y i) = c' ^ f.d * σ'.val n (f.cont_diff_at_complex_linear_apply P'.y i) := fun i => by
      rw [← e i, a1, show z' n = fun i => c' * σ'.val n (P'.y i) from funext e', DifferentialLieComparison.cont_diff_at_complex_linear_apply, DifferentialLieComparison.cont_diff_at_complex_linear_apply, a3 i]
      exact eval_smul_homogeneous_1 (f.hom i) c' _
    have blm_100 := evr_100 P.b
    rw [P.one, a2, mul_one] at blm_100
    refine ⟨fun h0 => hc (by rw [blm_100, h0, mul_zero]), fun i => mul_left_cancel₀ (pow_ne_zero f.d hc') ?_⟩
    rw [← evr_100 i, blm_100]
    ring
  have eva_108 : f.cont_diff_at_complex_linear_apply P'.y P.b ≠ 0 := fun h0 => by
    rw [h0] at key
    obtain ⟨n, h1, h2⟩ := (key.and σ'.place_val_zero).exists
    exact h1.1 h2
  have hy : ∀ i, σ'.coordinate_algebra_hom ((f.cont_diff_at_complex_linear_apply P'.y P.b)⁻¹ * f.cont_diff_at_complex_linear_apply P'.y i) = σ.coordinate_algebra_hom (P.y i) := fun i => by
    have h1 : σ.coordinate_algebra_hom (P.y i) * σ'.coordinate_algebra_hom (f.cont_diff_at_complex_linear_apply P'.y P.b) = σ'.coordinate_algebra_hom (f.cont_diff_at_complex_linear_apply P'.y i) :=
      Germ.coe_eq.2 (key.mono fun n hn => hn.2 i)
    rw [map_mul, map_inv₀, ← h1, mul_comm, mul_inv_cancel_right₀ ((map_ne_zero σ'.coordinate_algebra_hom).2 eva_108)]
  have hmem : ∀ u, σ.coordinate_algebra_hom u ∈ σ'.coordinate_algebra_hom.range := fun u => by
    have h1 : IntermediateField.adjoin base_field (Set.range P.y) ≤ σ'.coordinate_algebra_hom.fieldRange.comap σ.coordinate_algebra_hom :=
      IntermediateField.adjoin_le_iff.2 (by rintro _ ⟨i, rfl⟩; exact ⟨_, hy i⟩)
    exact h1 (P.gen.ge trivial)
  choose φ hφ using fun u => (AlgHom.mem_range _).1 (hmem u)
  have inj : Function.Injective σ'.coordinate_algebra_hom := σ'.coordinate_algebra_hom.toRingHom.injective
  exact ⟨⟨{ toFun := φ
            map_one' := inj (by rw [hφ, map_one, map_one])
            map_mul' := fun a b => inj (by rw [hφ, map_mul, map_mul, hφ, hφ])
            map_zero' := inj (by rw [hφ, map_zero, map_zero])
            map_add' := fun a b => inj (by rw [hφ, map_add, map_add, hφ, hφ])
            commutes' := fun c => inj (by rw [hφ, AlgHom.commutes, AlgHom.commutes]) },
    (f.cont_diff_at_complex_linear_apply P'.y P.b)⁻¹, fun i => inj ((hφ _).trans (hy i).symm)⟩⟩

end
end E291425
