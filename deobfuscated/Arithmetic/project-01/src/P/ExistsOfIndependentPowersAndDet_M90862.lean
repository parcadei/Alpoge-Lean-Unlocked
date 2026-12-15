module
public import P.MinpolyQuotientCoeffEqSum_M97636

@[expose] public section

noncomputable section
namespace w_arith.V.is_adapted_family.dedekind_ideal_condition_11
open NumberField Module Polynomial
open w_arith.translated_modular_norm (lie_hom_of_commutator number_field_log_bound)

variable {F : Type} [Field F] [NumberField F]

def etale_chart_of_vector {d : ℕ} {μ : Type} (θ : 𝓞 F) : (μ × Fin d → ℤ) →+ (μ → 𝓞 F) where
  toFun m i := ∑ a : Fin d, m (i, a) • θ ^ (a : ℕ)
  map_zero' := by funext i; simp
  map_add' m m' := by funext i; simp [add_smul, Finset.sum_add_distrib]

omit [NumberField F] in
theorem etale_chart_eq_power_sum {d : ℕ} {μ : Type} (θ : 𝓞 F) (m : μ × Fin d → ℤ) (i : μ) :
    etale_chart_of_vector θ m i = ∑ a : Fin d, m (i, a) • θ ^ (a : ℕ) := rfl

def integral_vector_subgroup {μ : Type} (y : μ → 𝓞 F) (w : ℕ) : AddSubgroup (μ → 𝓞 F) :=
  (AddMonoidHom.mk' (fun p : 𝓞 F × (μ → 𝓞 F) => fun i => p.1 * y i + (w : 𝓞 F) * p.2 i)
    (fun p q => by funext i; simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]; ring)).range

omit [NumberField F] in
theorem mem_congruence_module_iff {μ : Type} (y : μ → 𝓞 F) (w : ℕ) (z : μ → 𝓞 F) :
    z ∈ integral_vector_subgroup y w ↔ ∃ t : 𝓞 F, ∃ v : μ → 𝓞 F, ∀ i, t * y i + (w : 𝓞 F) * v i = z i := by
  unfold integral_vector_subgroup
  rw [AddMonoidHom.mem_range]
  constructor
  · rintro ⟨⟨t, v⟩, h⟩
    exact ⟨t, v, fun i => congrFun h i⟩
  · rintro ⟨t, v, h⟩
    exact ⟨⟨t, v⟩, funext h⟩

theorem derivation_product_le {n : ℤ} {E : ℝ} (hE : 0 ≤ E) (h : |(n : ℝ)| ≤ Real.exp E) : derivation_finset_prod n ≤ E := by
  have := integer_weight_le_log (Real.one_le_exp hE) h
  rwa [Real.log_exp] at this

section Laws
variable (exists_bihomogeneous_coordinates : integer_log_size_infinite_place_laws)
include exists_bihomogeneous_coordinates

theorem height_le_mul_integral {w : ℕ} (hw : 1 ≤ w) (x : 𝓞 F) : lie_hom_of_commutator x ≤ lie_hom_of_commutator ((w : 𝓞 F) * x) := by
  have h0 := integer_invariant_nonneg exists_bihomogeneous_coordinates ((w : 𝓞 F) * x)
  rw [log_bound_iff exists_bihomogeneous_coordinates x h0]
  intro σ
  have h1 := (log_bound_iff exists_bihomogeneous_coordinates ((w : 𝓞 F) * x) h0).mp le_rfl σ
  have h2 : σ (((w : 𝓞 F) * x : 𝓞 F) : F) = w * σ (x : F) := by
    rw [← InfinitePlace.norm_embedding_eq, ← InfinitePlace.norm_embedding_eq]
    simp only [RingOfIntegers.coe_eq_algebraMap, map_mul, map_natCast, norm_mul, Complex.norm_natCast]
  have h3 : 0 ≤ σ (x : F) := by rw [← InfinitePlace.norm_embedding_eq]; exact norm_nonneg _
  have h4 : σ (x : F) ≤ w * σ (x : F) := le_mul_of_one_le_left h3 (by exact_mod_cast hw)
  linarith

theorem chart_height_le {d : ℕ} {μ : Type} (θ : 𝓞 F) (m : μ × Fin d → ℤ) (i : μ) {E : ℝ} (hE : 0 ≤ E)
    (hm : ∀ a, |(m (i, a) : ℝ)| ≤ Real.exp E) : lie_hom_of_commutator (etale_chart_of_vector θ m i) ≤ E + d * lie_hom_of_commutator θ + d := by
  rw [etale_chart_eq_power_sum]
  have h_ne_zero_1249 := integer_invariant_nonneg exists_bihomogeneous_coordinates θ
  have h_loc_5629 : ∀ a ∈ (Finset.univ : Finset (Fin d)), lie_hom_of_commutator (m (i, a) • θ ^ (a : ℕ)) ≤ E + d * lie_hom_of_commutator θ := by
    intro a _
    have h1 := modular_norm_add exists_bihomogeneous_coordinates (m (i, a)) (θ ^ (a : ℕ))
    have h2 := derivation_product_le hE (hm a)
    have h3 := height_pow_le_mul exists_bihomogeneous_coordinates θ a
    have h4 : (a : ℝ) * lie_hom_of_commutator θ ≤ d * lie_hom_of_commutator θ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast a.isLt.le) h_ne_zero_1249
    linarith
  have hnn : 0 ≤ E + d * lie_hom_of_commutator θ := by
    have := mul_nonneg (Nat.cast_nonneg d : (0 : ℝ) ≤ d) h_ne_zero_1249
    linarith
  have h := height_sum_le_add_card exists_bihomogeneous_coordinates Finset.univ _ hnn h_loc_5629
  rwa [Finset.card_univ, Fintype.card_fin] at h

theorem order_transform_degree_bound {d : ℕ} {θ : 𝓞 F} {f : ℤ[X]} {Δ : ℤ} {co : 𝓞 F →+ (Fin d → ℤ)}
    (hT : MonicFieldPresentation F d θ f Δ co) (a : ℕ) : lie_hom_of_commutator (polynomial_order_transform f θ a) ≤ (d + 1) * primitiveElementConstant_1 d * number_field_log_bound F + d := by
  unfold polynomial_order_transform
  have hD : 1 ≤ number_field_log_bound F := one_le_number_field_log_bound_1 exists_bihomogeneous_coordinates
  have hθ : lie_hom_of_commutator θ ≤ primitiveElementConstant_1 d * number_field_log_bound F := hT.hθ
  have h_ne_zero_1249 := integer_invariant_nonneg exists_bihomogeneous_coordinates θ
  have h_loc_5629 : ∀ i ∈ Finset.range (f.natDegree - a),
      lie_hom_of_commutator (f.coeff (a + 1 + i) • θ ^ i) ≤ (d + 1) * primitiveElementConstant_1 d * number_field_log_bound F := by
    intro i hi
    rw [Finset.mem_range, hT.nat_degree_eq_1] at hi
    have h1 := modular_norm_add exists_bihomogeneous_coordinates (f.coeff (a + 1 + i)) (θ ^ i)
    have h2 : derivation_finset_prod (f.coeff (a + 1 + i)) ≤ primitiveElementConstant_1 d * number_field_log_bound F := hT.coeff_le_log_bound (a + 1 + i)
    have h3 := height_pow_le_mul exists_bihomogeneous_coordinates θ i
    have h4 : (i : ℝ) * lie_hom_of_commutator θ ≤ d * (primitiveElementConstant_1 d * number_field_log_bound F) :=
      mul_le_mul (by exact_mod_cast (by omega : i ≤ d)) hθ h_ne_zero_1249 (Nat.cast_nonneg _)
    linarith
  have hnn : 0 ≤ (d + 1) * (primitiveElementConstant_1 d : ℝ) * number_field_log_bound F :=
    mul_nonneg (mul_nonneg (by positivity) (Nat.cast_nonneg _)) (by linarith)
  have h := height_sum_le_add_card exists_bihomogeneous_coordinates _ _ hnn h_loc_5629
  rw [Finset.card_range] at h
  have : ((f.natDegree - a : ℕ) : ℝ) ≤ d := by rw [hT.nat_degree_eq_1]; exact_mod_cast Nat.sub_le d a
  linarith

theorem integral_coordinate_estimate {d : ℕ} {θ : 𝓞 F} {f : ℤ[X]} {Δ : ℤ} {co : 𝓞 F →+ (Fin d → ℤ)}
    (hT : MonicFieldPresentation F d θ f Δ co) {μ : Type} [Fintype μ] (y : μ → 𝓞 F) (w B : ℕ) {L Y : ℝ} (hB : 1 ≤ B)
    (hY : ∀ i, lie_hom_of_commutator (y i) ≤ Y)
    (hsize : (Fintype.card (μ × Fin d) : ℝ) * B * Real.exp (Y + (d + 1) * primitiveElementConstant_1 d * number_field_log_bound F) < w)
    (h_loc_18716 : Real.log B + (d + 1) * primitiveElementConstant_1 d * number_field_log_bound F + 2 * d ≤ L)
    (hrel : ∀ c : μ → 𝓞 F, (∀ i, lie_hom_of_commutator (c i) ≤ L) → ∑ i, c i * y i = 0 → c = 0) :
    exists_symplectic_action_with_shift.Core.lattice_box_condition ((integral_vector_subgroup y w).comap (etale_chart_of_vector (d := d) θ)) w B := by
  classical
  intro l hl height_ratio_le
  have hD : 1 ≤ number_field_log_bound F := one_le_number_field_log_bound_1 exists_bihomogeneous_coordinates
  have hθ : lie_hom_of_commutator θ ≤ primitiveElementConstant_1 d * number_field_log_bound F := hT.hθ
  have h_ne_zero_1249 := integer_invariant_nonneg exists_bihomogeneous_coordinates θ
  have h_loc_22355 : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have h_mem_816 : ∀ j : Fin d, ∑ p : μ × Fin d, l p * co (θ ^ (j : ℕ) * y p.1) p.2 = 0 := by
    intro j
    have hmem : (fun p : μ × Fin d => co (θ ^ (j : ℕ) * y p.1) p.2) ∈
        (integral_vector_subgroup y w).comap (etale_chart_of_vector (d := d) θ) := by
      rw [AddSubgroup.mem_comap, mem_congruence_module_iff]
      refine ⟨(Δ : 𝓞 F) * θ ^ (j : ℕ), 0, fun i => ?_⟩
      rw [etale_chart_eq_power_sum, Pi.zero_apply, mul_zero, add_zero]
      show (Δ : 𝓞 F) * θ ^ (j : ℕ) * y i = ∑ a : Fin d, co (θ ^ (j : ℕ) * y i) a • θ ^ (a : ℕ)
      rw [← hT.coord]
      ring
    have h_loc_17015 := height_ratio_le _ hmem
    apply Int.eq_zero_of_abs_lt_dvd h_loc_17015
    have hm : ∀ p : μ × Fin d,
        |(co (θ ^ (j : ℕ) * y p.1) p.2 : ℝ)| ≤ Real.exp (Y + (d + 1) * primitiveElementConstant_1 d * number_field_log_bound F) := by
      intro p
      refine (abs_int_cast_le_exp _).trans (Real.exp_le_exp.mpr ?_)
      have h1 : derivation_finset_prod (co (θ ^ (j : ℕ) * y p.1) p.2) ≤ lie_hom_of_commutator (θ ^ (j : ℕ) * y p.1) + primitiveElementConstant_1 d * number_field_log_bound F :=
        hT.coeff_le_log_house_add (θ ^ (j : ℕ) * y p.1) p.2
      have h2 := modular_size_mul_le exists_bihomogeneous_coordinates (θ ^ (j : ℕ)) (y p.1)
      have h3 := height_pow_le_mul exists_bihomogeneous_coordinates θ j
      have h4 : (j : ℝ) * lie_hom_of_commutator θ ≤ d * (primitiveElementConstant_1 d * number_field_log_bound F) :=
        mul_le_mul (by exact_mod_cast j.isLt.le) hθ h_ne_zero_1249 (Nat.cast_nonneg _)
      have h5 := hY p.1
      linarith
    have hsum : |((∑ p : μ × Fin d, l p * co (θ ^ (j : ℕ) * y p.1) p.2 : ℤ) : ℝ)| < w := by
      push_cast
      refine lt_of_le_of_lt ?_ hsize
      calc |∑ p : μ × Fin d, (l p : ℝ) * co (θ ^ (j : ℕ) * y p.1) p.2|
          ≤ ∑ p : μ × Fin d, |(l p : ℝ) * co (θ ^ (j : ℕ) * y p.1) p.2| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _p : μ × Fin d, (B : ℝ) * Real.exp (Y + (d + 1) * primitiveElementConstant_1 d * number_field_log_bound F) := by
            refine Finset.sum_le_sum (fun p _ => ?_)
            rw [abs_mul]
            exact mul_le_mul (by exact_mod_cast hl p) (hm p) (abs_nonneg _) (Nat.cast_nonneg _)
        _ = (Fintype.card (μ × Fin d) : ℝ) * B * Real.exp (Y + (d + 1) * primitiveElementConstant_1 d * number_field_log_bound F) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            ring
    exact_mod_cast hsum
  obtain ⟨h_loc_544, eva_108⟩ := power_basis_coordinate_orthogonality hT y l h_mem_816
  by_contra hlo_200
  apply eva_108 hlo_200
  apply hrel _ _ h_loc_544
  intro i
  have h_loc_5629 : ∀ a ∈ (Finset.univ : Finset (Fin d)),
      lie_hom_of_commutator (l (i, a) • polynomial_order_transform f θ a) ≤ Real.log B + ((d + 1) * primitiveElementConstant_1 d * number_field_log_bound F + d) := by
    intro a _
    have h1 := modular_norm_add exists_bihomogeneous_coordinates (l (i, a)) (polynomial_order_transform f θ a)
    have h2 : derivation_finset_prod (l (i, a)) ≤ Real.log B := integer_weight_le_log h_loc_22355 (by exact_mod_cast hl (i, a))
    have h3 := order_transform_degree_bound exists_bihomogeneous_coordinates hT a
    linarith
  have hnn : 0 ≤ Real.log B + ((d + 1) * primitiveElementConstant_1 d * number_field_log_bound F + d) := by
    have h1 := Real.log_nonneg h_loc_22355
    have h2 : 0 ≤ (d + 1) * (primitiveElementConstant_1 d : ℝ) * number_field_log_bound F :=
      mul_nonneg (mul_nonneg (by positivity) (Nat.cast_nonneg _)) (by linarith)
    have h3 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    linarith
  have h := height_sum_le_add_card exists_bihomogeneous_coordinates Finset.univ _ hnn h_loc_5629
  rw [Finset.card_univ, Fintype.card_fin] at h
  linarith

end Laws

theorem exists_of_independent_powers_and_det {d : ℕ} {θ : 𝓞 F}
    (hind : LinearIndependent ℚ (fun a : Fin d => (θ : F) ^ (a : ℕ))) (hd : finrank ℚ F = d)
    {μ : Type} [Fintype μ] [DecidableEq μ] (v : μ × Fin d → μ × Fin d → ℤ) (wed_100 : (Matrix.of v).det ≠ 0) :
    ∃ e : μ → μ × Fin d, (Matrix.of fun k i => etale_chart_of_vector θ (v (e k)) i).det ≠ 0 := by
  classical
  let φQ : (μ × Fin d → ℚ) →ₗ[ℚ] (μ → F) := LinearMap.pi fun i =>
    ∑ a : Fin d, (LinearMap.proj (i, a) : (μ × Fin d → ℚ) →ₗ[ℚ] ℚ).smulRight ((θ : F) ^ (a : ℕ))
  have h_loc_24882 : ∀ m i, φQ m i = ∑ a : Fin d, m (i, a) • (θ : F) ^ (a : ℕ) := by
    intro m i
    simp [φQ]
  have hinj : Function.Injective φQ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro m hm
    funext p
    have h := congrFun hm p.1
    rw [h_loc_24882, Pi.zero_apply] at h
    exact Fintype.linearIndependent_iff.mp hind (fun a => m (p.1, a)) h p.2
  let q : μ × Fin d → μ × Fin d → ℚ := fun b p => (v b p : ℚ)
  have hq : LinearIndependent ℚ q := by
    have h1 : ((Int.castRingHom ℚ).mapMatrix (Matrix.of v)).det ≠ 0 := by
      rw [← RingHom.map_det, eq_intCast]
      exact Int.cast_ne_zero.mpr wed_100
    exact Matrix.linearIndependent_rows_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr (Ne.isUnit h1))
  let r : μ × Fin d → (μ → F) := fun b => φQ (q b)
  have hr : LinearIndependent ℚ r := hq.map' φQ (LinearMap.ker_eq_bot.mpr hinj)
  have hcard : Fintype.card (μ × Fin d) = finrank ℚ (μ → F) := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul, hd, Fintype.card_prod,
      Fintype.card_fin]
  have h_loc_8334 : Submodule.span ℚ (Set.range r) = ⊤ := hr.span_eq_top_of_card_eq_finrank' hcard
  have h_loc_21547 : ∀ z : μ → F, z ∈ Submodule.span F (Set.range r) := by
    intro z
    have hz : z ∈ Submodule.span ℚ (Set.range r) := by rw [h_loc_8334]; trivial
    exact Submodule.span_le_restrictScalars ℚ F (Set.range r) hz
  obtain ⟨s, hs, hlo_136, hli⟩ := exists_linearIndependent F (Set.range r)
  let bs : Basis s F (μ → F) := Basis.mk hli (by
    rw [Subtype.range_coe, hlo_136]
    intro z _
    exact h_loc_21547 z)
  let e0 : s ≃ μ := bs.indexEquiv (Pi.basisFun F μ)
  have hmem : ∀ k : μ, ∃ b, r b = ((e0.symm k : s) : μ → F) := fun k => hs (e0.symm k).2
  choose e he using hmem
  refine ⟨e, ?_⟩
  have h_linIndep_29 : LinearIndependent F (fun k : μ => ((e0.symm k : s) : μ → F)) := hli.comp _ e0.symm.injective
  have hunit := Matrix.linearIndependent_rows_iff_isUnit.mp h_linIndep_29
  have h_loc_20710 := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  have h_loc_21243 : (algebraMap (𝓞 F) F).mapMatrix (Matrix.of fun k i => etale_chart_of_vector θ (v (e k)) i) =
      Matrix.of fun k => ((e0.symm k : s) : μ → F) := by
    ext k i
    rw [Matrix.of_apply, ← he k]
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, etale_chart_eq_power_sum, map_sum,
      map_pow, r, h_loc_24882, q, Rat.smul_def, Rat.cast_intCast, zsmul_eq_mul, RingOfIntegers.coe_eq_algebraMap,
      map_mul, map_intCast]
  intro h0
  apply h_loc_20710.ne_zero
  have h1 : (algebraMap (𝓞 F) F) (Matrix.of fun k i => etale_chart_of_vector θ (v (e k)) i).det = 0 := by rw [h0, map_zero]
  rw [RingHom.map_det, h_loc_21243] at h1
  exact h1

theorem number_field_matrix_of_residue (exists_bihomogeneous_coordinates : integer_log_size_infinite_place_laws) (indep : exists_symplectic_action_with_shift.Core.matrix_determinant_condition)
    (residue : number_field_polynomial_condition_49) : arithmetic_polynomial_data_1 := by
  intro d μ _ _
  classical
  obtain ⟨ValuationPullbackBounds, h_loc_1261⟩ := residue d
  set M : ℕ := Fintype.card (μ × Fin d) with hM
  set K : ℝ := (primitiveElementConstant_1 d : ℝ) with hK
  set C1 : ℝ := (d + 1) * K + 2 * d + M + 2 with integral_finset
  set h_loc_2188 : ℝ := max ValuationPullbackBounds 0 with h_arg_885
  refine ⟨C1 + d * K + 3 * M + 2 * d + h_loc_2188 + 3, ?_⟩
  intro F _ _ hd y w L Y hL hY hw hrel
  set C : ℝ := C1 + d * K + 3 * M + 2 * d + h_loc_2188 + 3 with hC
  set D : ℝ := number_field_log_bound F with h_arg_1973
  have hD : 1 ≤ D := one_le_number_field_log_bound_1 exists_bihomogeneous_coordinates
  have hK0 : 0 ≤ K := Nat.cast_nonneg _
  have first_period_eq : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have has_matrix_derivative_at_ratio : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have h_le_7629 : 0 ≤ h_loc_2188 := le_max_right _ _
  have h_le_2641 : ValuationPullbackBounds ≤ h_loc_2188 := le_max_left _ _
  have h_le_7832 : (d + 1) * K * D + (2 * d + M + 2) ≤ C1 * D := by
    have := mul_le_mul_of_nonneg_left hD (show (0 : ℝ) ≤ 2 * d + M + 2 by positivity)
    rw [integral_finset]
    nlinarith [mul_nonneg (mul_nonneg (show (0 : ℝ) ≤ d + 1 by positivity) hK0) (show (0 : ℝ) ≤ D - 1 by linarith)]
  have h_le_7027 : 0 ≤ C1 * D := by
    have := mul_nonneg (mul_nonneg (show (0 : ℝ) ≤ d + 1 by positivity) hK0) (show (0 : ℝ) ≤ D by linarith)
    linarith
  have h_loc_6911 : C * D = C1 * D + d * K * D + 3 * M * D + 2 * d * D + h_loc_2188 * D + 3 * D := by rw [hC]; ring
  have h_loc_17268 : (M : ℝ) ≤ M * D := le_mul_of_one_le_right first_period_eq hD
  have h_loc_20489 : (d : ℝ) ≤ d * D := le_mul_of_one_le_right has_matrix_derivative_at_ratio hD
  have h_le_1012 : 0 ≤ d * K * D := mul_nonneg (mul_nonneg has_matrix_derivative_at_ratio hK0) (by linarith)
  have h_le_4054 : ValuationPullbackBounds * D ≤ h_loc_2188 * D := mul_le_mul_of_nonneg_right h_le_2641 (by linarith)
  have h_le_2354 : 0 ≤ h_loc_2188 * D := mul_nonneg h_le_7629 (by linarith)
  rcases isEmpty_or_nonempty μ with hμ | ⟨⟨i0⟩⟩
  · refine ⟨fun _ => 0, fun _ _ => 0, ?_, fun b => isEmptyElim b⟩
    rw [Matrix.det_isEmpty]
    exact one_ne_zero
  have h_mem_1528 : 0 ≤ Y := (integer_invariant_nonneg exists_bihomogeneous_coordinates (y i0)).trans (hY i0)
  have hw1 : 1 ≤ w := by
    rcases Nat.eq_zero_or_pos w with h | h
    · exfalso
      rw [h, Nat.cast_zero, Real.log_zero] at hw
      linarith
    · exact h
  have h_loc_11357 : (1 : ℝ) ≤ w := by exact_mod_cast hw1
  have h_loc_18312 : Real.exp (Real.log w) = w := Real.exp_log (by linarith)
  have hw0 : (w : 𝓞 F) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h_loc_20566 : lie_hom_of_commutator (w : 𝓞 F) = Real.log w := by
    have := log_height_int_cast exists_bihomogeneous_coordinates (F := F) (w : ℤ)
    rwa [Int.cast_natCast, log_int_cast_nat hw1] at this
  have hle_124 : 0 ≤ Real.log w := Real.log_nonneg h_loc_11357
  set B : ℕ := ⌊Real.exp (L - C1 * D)⌋₊ with h_arg_4920
  rcases Nat.eq_zero_or_pos B with hB0 | h_lt_849
  ·
    have h_loc_6968 : L < C1 * D := by
      have h1 := Nat.floor_eq_zero.mp hB0
      have h2 : L - C1 * D < 0 := Real.exp_lt_exp.mp (by rw [Real.exp_zero]; exact h1)
      linarith
    refine ⟨fun _ => 0, fun b i => if b = i then 1 else 0, ?_, ?_⟩
    · have hdiag : (Matrix.of fun b i => (0 : 𝓞 F) * y i + (w : 𝓞 F) * (if b = i then 1 else 0)) =
          Matrix.diagonal (fun _ => (w : 𝓞 F)) := by
        ext b i
        by_cases pri_105 : b = i
        · simp [pri_105]
        · simp [pri_105, Matrix.diagonal_apply_ne _ pri_105]
      simp only
      rw [hdiag, Matrix.det_diagonal, Finset.prod_const]
      exact pow_ne_zero _ hw0
    · intro b i
      simp only
      refine ⟨?_, ?_, ?_⟩
      · by_cases pri_105 : b = i
        · rw [if_pos pri_105, zero_mul, zero_add, mul_one, h_loc_20566]
          linarith
        · rw [if_neg pri_105, zero_mul, zero_add, mul_zero, lie_hom_map_zero exists_bihomogeneous_coordinates]
          linarith
      · rw [lie_hom_map_zero exists_bihomogeneous_coordinates]
        linarith
      · by_cases pri_105 : b = i
        · rw [if_pos pri_105, translated_modular_norm_one exists_bihomogeneous_coordinates]
          linarith
        · rw [if_neg pri_105, lie_hom_map_zero exists_bihomogeneous_coordinates]
          linarith
  have hB1 : 1 ≤ B := h_lt_849
  have h_loc_22355 : (1 : ℝ) ≤ B := by exact_mod_cast hB1
  have h_loc_22652 : (B : ℝ) ≤ Real.exp (L - C1 * D) := Nat.floor_le (Real.exp_pos _).le
  have h_lt_159 : Real.exp (L - C1 * D) < B + 1 := Nat.lt_floor_add_one _
  have h_le_7457 : Real.log B ≤ L - C1 * D := (Real.log_le_iff_le_exp (by linarith)).mpr h_loc_22652
  obtain ⟨θ, f, Δ, co, hT⟩ := number_field_polynomial_hypothesis_holds_1 F d hd
  have hθ : lie_hom_of_commutator θ ≤ K * D := hT.hθ
  have h_ne_zero_1249 := integer_invariant_nonneg exists_bihomogeneous_coordinates θ
  have hind := NumberFieldPolynomial_6.powers_independent_over_rationals d θ hT.indep
  have h_loc_18716 : Real.log B + (d + 1) * primitiveElementConstant_1 d * number_field_log_bound F + 2 * d ≤ L := by
    have : Real.log B + (d + 1) * K * D + 2 * d ≤ L := by linarith
    exact this
  have hsize : (Fintype.card (μ × Fin d) : ℝ) * B * Real.exp (Y + (d + 1) * primitiveElementConstant_1 d * number_field_log_bound F) < w := by
    have h1 : (M : ℝ) ≤ Real.exp M := by linarith [Real.add_one_le_exp (M : ℝ)]
    have h2 : (M : ℝ) * B ≤ Real.exp M * Real.exp (L - C1 * D) :=
      mul_le_mul h1 h_loc_22652 (by linarith) (Real.exp_pos _).le
    have h3 : (M : ℝ) + (L - C1 * D) + (Y + (d + 1) * K * D) < Real.log w := by linarith
    calc (Fintype.card (μ × Fin d) : ℝ) * B * Real.exp (Y + (d + 1) * primitiveElementConstant_1 d * number_field_log_bound F)
        = (M : ℝ) * B * Real.exp (Y + (d + 1) * K * D) := rfl
      _ ≤ Real.exp M * Real.exp (L - C1 * D) * Real.exp (Y + (d + 1) * K * D) :=
          mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
      _ = Real.exp (M + (L - C1 * D) + (Y + (d + 1) * K * D)) := by rw [← Real.exp_add, ← Real.exp_add]
      _ < Real.exp (Real.log w) := Real.exp_lt_exp.mpr h3
      _ = w := h_loc_18312
  have h_loc_16550 := integral_coordinate_estimate exists_bihomogeneous_coordinates hT y w B hB1 hY hsize h_loc_18716 hrel
  have hU : ∀ m : μ × Fin d → ℤ, (w : ℤ) • m ∈ (integral_vector_subgroup y w).comap (etale_chart_of_vector (d := d) θ) := by
    intro m
    rw [AddSubgroup.mem_comap, mem_congruence_module_iff]
    refine ⟨0, etale_chart_of_vector θ m, fun i => ?_⟩
    rw [zero_mul, zero_add, etale_chart_eq_power_sum, etale_chart_eq_power_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Pi.smul_apply, smul_eq_mul, zsmul_eq_mul, zsmul_eq_mul]
    push_cast
    ring
  obtain ⟨v, h_mem_2482, dif_105, h_loc_3659⟩ := indep (μ × Fin d) ((integral_vector_subgroup y w).comap (etale_chart_of_vector (d := d) θ)) w B
    (by omega) (by omega) hU h_loc_16550
  rw [← hM] at h_loc_3659
  obtain ⟨e, he⟩ := exists_of_independent_powers_and_det hind hd v dif_105
  have h_exists_172 : ∀ k : μ, ∃ t : 𝓞 F, ∃ u : μ → 𝓞 F, ∀ i, t * y i + (w : 𝓞 F) * u i = etale_chart_of_vector θ (v (e k)) i := by
    intro k
    have := h_mem_2482 (e k)
    rwa [AddSubgroup.mem_comap, mem_congruence_module_iff] at this
  choose P U hP using h_exists_172
  have hres : ∀ k : μ, ∃ t : 𝓞 F, ((w : ℤ) : 𝓞 F) ∣ P k - t ∧ lie_hom_of_commutator t ≤ derivation_finset_prod (w : ℤ) + ValuationPullbackBounds * D :=
    fun k => h_loc_1261 F hd (P k) (w : ℤ) (by exact_mod_cast (by omega : w ≠ 0))
  choose T h_arg_4961 h_arg_11405 using hres
  choose Q hQ using h_arg_4961
  have hentry : ∀ k i, T k * y i + (w : 𝓞 F) * (U k i + Q k * y i) = etale_chart_of_vector θ (v (e k)) i := by
    intro k i
    have h1 := hP k i
    have h2 := hQ k
    rw [Int.cast_natCast] at h2
    rw [← h1]
    linear_combination (-(y i)) * h2
  have h_le_3177 : ∀ k p, |(v (e k) p : ℝ)| ≤ Real.exp (Real.log w + 2 * M + (C1 * D - L) / 2) := by
    intro k p
    refine (h_loc_3659 (e k) p).trans ?_
    set z : ℝ := M + (C1 * D - L) / 2 with hz
    have hsq : Real.sqrt ((M : ℝ) / B) ≤ Real.exp z := by
      rw [← Real.sqrt_sq (Real.exp_pos z).le]
      apply Real.sqrt_le_sqrt
      have e1 : Real.exp z ^ 2 = Real.exp (2 * M) * Real.exp (C1 * D - L) := by
        rw [sq, ← Real.exp_add, ← Real.exp_add]
        congr 1
        rw [hz]
        ring
      have e2 : Real.exp (L - C1 * D) * Real.exp (C1 * D - L) = 1 := by
        rw [← Real.exp_add]
        simp
      have spe_100 : 2 * (M : ℝ) + 1 ≤ Real.exp (2 * M) := by linarith [Real.add_one_le_exp (2 * (M : ℝ))]
      have hu := Real.exp_pos (C1 * D - L)
      have h5 : 1 ≤ 2 * B * Real.exp (C1 * D - L) := by
        have h_le_8005 : Real.exp (L - C1 * D) ≤ 2 * B := by linarith
        have h_loc_21054 := mul_le_mul_of_nonneg_right h_le_8005 hu.le
        linarith
      rw [e1, div_le_iff₀ (by linarith)]
      have abv_100 : (M : ℝ) ≤ M * (2 * B * Real.exp (C1 * D - L)) := le_mul_of_one_le_right first_period_eq h5
      have h_loc_9582 : 0 ≤ Real.exp (C1 * D - L) * B := by positivity
      have h7 : (2 * M + 1) * (Real.exp (C1 * D - L) * B) ≤ Real.exp (2 * M) * (Real.exp (C1 * D - L) * B) :=
        mul_le_mul_of_nonneg_right spe_100 h_loc_9582
      have finite_prime_condition_of_max_valuation_diff : (2 * (M : ℝ) + 1) * (Real.exp (C1 * D - L) * B) =
          M * (2 * B * Real.exp (C1 * D - L)) + Real.exp (C1 * D - L) * B := by ring
      have integral_polynomial_hypothesis_of_aux_conditions : Real.exp (2 * M) * Real.exp (C1 * D - L) * B =
          Real.exp (2 * M) * (Real.exp (C1 * D - L) * B) := by ring
      rw [integral_polynomial_hypothesis_of_aux_conditions]
      linarith
    have h1 : (M : ℝ) + 1 ≤ Real.exp M := Real.add_one_le_exp _
    have h2 : ((M : ℝ) + 1) * Real.sqrt ((M : ℝ) / B) ≤ Real.exp M * Real.exp z :=
      mul_le_mul h1 hsq (Real.sqrt_nonneg _) (Real.exp_pos _).le
    calc (w : ℝ) * (((M : ℝ) + 1) * Real.sqrt ((M : ℝ) / B))
        ≤ Real.exp (Real.log w) * (Real.exp M * Real.exp z) := by
          rw [h_loc_18312]
          exact mul_le_mul_of_nonneg_left h2 (by linarith)
      _ = Real.exp (Real.log w + 2 * M + (C1 * D - L) / 2) := by
          rw [← Real.exp_add, ← Real.exp_add]
          congr 1
          rw [hz]
          ring
  have h_le_7022 : ∀ k i, lie_hom_of_commutator (etale_chart_of_vector θ (v (e k)) i) ≤ Real.log w - L / 2 + (C - 1) * D := by
    intro k i
    have h_loc_1940 : 0 ≤ Real.log w + 2 * M + (C1 * D - L) / 2 := by linarith
    have h1 := chart_height_le exists_bihomogeneous_coordinates θ (v (e k)) i h_loc_1940 (fun a => h_le_3177 k (i, a))
    have h2 : (d : ℝ) * lie_hom_of_commutator θ ≤ d * (K * D) := mul_le_mul_of_nonneg_left hθ has_matrix_derivative_at_ratio
    have h3 : (C - 1) * D = C * D - D := by ring
    linarith
  refine ⟨T, fun k i => U k i + Q k * y i, ?_, ?_⟩
  · have h_loc_21243 : (Matrix.of fun k i => T k * y i + (w : 𝓞 F) * (U k i + Q k * y i)) =
        Matrix.of fun k i => etale_chart_of_vector θ (v (e k)) i := by
      exact Matrix.ext fun k i => hentry k i
    rw [h_loc_21243]
    exact he
  · intro k i
    have pol_110 : lie_hom_of_commutator (T k) ≤ Real.log w + ValuationPullbackBounds * D := by
      have := h_arg_11405 k
      rwa [log_int_cast_nat hw1] at this
    have h_loc_2078 : lie_hom_of_commutator (T k * y i) ≤ Real.log w + ValuationPullbackBounds * D + Y := by
      linarith [modular_size_mul_le exists_bihomogeneous_coordinates (T k) (y i), hY i]
    refine ⟨?_, ?_, ?_⟩
    · rw [hentry]
      have := h_le_7022 k i
      have h3 : (C - 1) * D = C * D - D := by ring
      linarith
    · linarith
    · have hmul := height_le_mul_integral exists_bihomogeneous_coordinates hw1 (U k i + Q k * y i)
      have hsub : (w : 𝓞 F) * (U k i + Q k * y i) = etale_chart_of_vector θ (v (e k)) i + -(T k * y i) := by
        rw [← hentry]
        ring
      have h1 := modular_norm_bound exists_bihomogeneous_coordinates (etale_chart_of_vector θ (v (e k)) i) (-(T k * y i))
      rw [norm_neg_2 exists_bihomogeneous_coordinates] at h1
      have h2 := h_le_7022 k i
      have h3 : (C - 1) * D = C * D - D := by ring
      have h4 : max (lie_hom_of_commutator (etale_chart_of_vector θ (v (e k)) i)) (lie_hom_of_commutator (T k * y i)) ≤
          max (Real.log w - L / 2 + (C - 1) * D) (Real.log w + ValuationPullbackBounds * D + Y) := max_le_max h2 h_loc_2078
      rw [hsub] at hmul
      have h5 : max (Real.log w - L / 2 + (C - 1) * D) (Real.log w + ValuationPullbackBounds * D + Y) + 1 ≤ 2 * Real.log w := by
        rcases max_cases (Real.log w - L / 2 + (C - 1) * D) (Real.log w + ValuationPullbackBounds * D + Y) with ⟨h, _⟩ | ⟨h, _⟩ <;>
          rw [h] <;> linarith
      linarith

end w_arith.V.is_adapted_family.dedekind_ideal_condition_11

namespace w_arith.V.is_adapted_family
open dedekind_ideal_condition_11

theorem integral_polynomial_criterion_2 : polynomial_data_of_determinant_condition := fun exists_bihomogeneous_coordinates indep =>
  ⟨field_bound_of_coordinate_bound exists_bihomogeneous_coordinates, number_field_matrix_of_residue exists_bihomogeneous_coordinates indep (field_bound_of_coordinate_bound exists_bihomogeneous_coordinates)⟩

end w_arith.V.is_adapted_family
