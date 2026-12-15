module
public import P.IndependentTriple_M16869
public import P.ExistsMonicFieldPresentation_M89042
public import P.ExistsBoundedNatForPowerSumAdjoin_M54439
public import P.TensorPowerHeightLe_M37527
public import P.IntegersCoeEqAlgebraMap_M54797
public import P.ArithmeticHeightConditionHolds_M26455

@[expose] public section

noncomputable section
namespace w_arith.V.is_adapted_family.dedekind_ideal_condition_11
open NumberField Module
open w_arith.translated_modular_norm (lie_hom_of_commutator number_field_log_bound)

theorem number_field_polynomial_hypothesis_holds_1 : number_field_polynomial_hypothesis_7 :=
  exists_monic_field_presentation exists_bounded_nat_for_power_sum_adjoin arithmetic_height_condition_holds_1 monic_specialization_bound coordinate_growth_bound_2

theorem arithmetic_product_nonneg (n : ℤ) : 0 ≤ derivation_finset_prod n := Real.log_nonneg (le_max_left _ _)

theorem abs_int_cast_le_exp (n : ℤ) : |(n : ℝ)| ≤ Real.exp (derivation_finset_prod n) := by
  unfold derivation_finset_prod
  rw [Real.exp_log (lt_max_of_lt_left one_pos)]
  exact le_max_right _ _

theorem integer_product_bound_mono {m n : ℤ} (h : |(m : ℝ)| ≤ |(n : ℝ)|) : derivation_finset_prod m ≤ derivation_finset_prod n := by
  unfold derivation_finset_prod
  exact Real.log_le_log (lt_max_of_lt_left one_pos) (max_le_max le_rfl h)

theorem integer_weight_le_log {n : ℤ} {B : ℝ} (hB : 1 ≤ B) (h : |(n : ℝ)| ≤ B) : derivation_finset_prod n ≤ Real.log B := by
  unfold derivation_finset_prod
  exact Real.log_le_log (lt_max_of_lt_left one_pos) (max_le hB h)

theorem integer_height_mul_le (m n : ℤ) : derivation_finset_prod (m * n) ≤ derivation_finset_prod m + derivation_finset_prod n := by
  unfold derivation_finset_prod
  rw [← Real.log_mul (lt_max_of_lt_left one_pos).ne' (lt_max_of_lt_left one_pos).ne']
  apply Real.log_le_log (lt_max_of_lt_left one_pos)
  push_cast
  rw [abs_mul]
  exact max_le (one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _))
    (mul_le_mul (le_max_right _ _) (le_max_right _ _) (abs_nonneg _) (zero_le_one.trans (le_max_left _ _)))

theorem log_int_cast_nat {w : ℕ} (hw : 1 ≤ w) : derivation_finset_prod (w : ℤ) = Real.log w := by
  unfold derivation_finset_prod
  have : (1 : ℝ) ≤ w := by exact_mod_cast hw
  push_cast
  rw [abs_of_nonneg (by positivity), max_eq_right this]

section Laws
variable (exists_bihomogeneous_coordinates : integer_log_size_infinite_place_laws) {F : Type} [Field F] [NumberField F]
include exists_bihomogeneous_coordinates

theorem one_le_number_field_log_bound_1 : 1 ≤ number_field_log_bound F := (exists_bihomogeneous_coordinates F).1

theorem modular_size_mul_le (x y : 𝓞 F) : lie_hom_of_commutator (x * y) ≤ lie_hom_of_commutator x + lie_hom_of_commutator y := ((exists_bihomogeneous_coordinates F).2 x y).1

theorem modular_norm_bound (x y : 𝓞 F) : lie_hom_of_commutator (x + y) ≤ max (lie_hom_of_commutator x) (lie_hom_of_commutator y) + 1 := ((exists_bihomogeneous_coordinates F).2 x y).2.1

theorem norm_neg_2 (x : 𝓞 F) : lie_hom_of_commutator (-x) = lie_hom_of_commutator x := ((exists_bihomogeneous_coordinates F).2 x x).2.2.1

theorem integer_invariant_nonneg (x : 𝓞 F) : 0 ≤ lie_hom_of_commutator x := ((exists_bihomogeneous_coordinates F).2 x x).2.2.2.1

theorem commutator_bound_of_mul (x : 𝓞 F) {y : 𝓞 F} (hy : y ≠ 0) :
    lie_hom_of_commutator x ≤ lie_hom_of_commutator (x * y) + ((finrank ℚ F : ℝ) - 1) * lie_hom_of_commutator y :=
  ((exists_bihomogeneous_coordinates F).2 x y).2.2.2.2.1 hy

theorem log_bound_iff (x : 𝓞 F) {L : ℝ} (hL : 0 ≤ L) :
    lie_hom_of_commutator x ≤ L ↔ ∀ w : InfinitePlace F, w (x : F) ≤ Real.exp L :=
  ((exists_bihomogeneous_coordinates F).2 x x).2.2.2.2.2.2.2.2.1 L hL

theorem log_height_int_cast (n : ℤ) : lie_hom_of_commutator (n : 𝓞 F) = derivation_finset_prod n := ((exists_bihomogeneous_coordinates F).2 0 0).2.2.2.2.2.2.2.2.2 n

theorem lie_hom_map_zero : lie_hom_of_commutator (0 : 𝓞 F) = 0 := by
  have h := log_height_int_cast exists_bihomogeneous_coordinates (F := F) 0
  rw [Int.cast_zero] at h
  rw [h]
  simp [derivation_finset_prod]

theorem translated_modular_norm_one : lie_hom_of_commutator (1 : 𝓞 F) = 0 := by
  have h := log_height_int_cast exists_bihomogeneous_coordinates (F := F) 1
  rw [Int.cast_one] at h
  rw [h]
  simp [derivation_finset_prod]

theorem height_pow_le_mul (x : 𝓞 F) (n : ℕ) : lie_hom_of_commutator (x ^ n) ≤ n * lie_hom_of_commutator x := by
  induction n with
  | zero => simp [translated_modular_norm_one exists_bihomogeneous_coordinates]
  | succ n ih =>
    rw [pow_succ]
    push_cast
    linarith [modular_size_mul_le exists_bihomogeneous_coordinates (x ^ n) x]

theorem modular_norm_add (n : ℤ) (x : 𝓞 F) : lie_hom_of_commutator (n • x) ≤ derivation_finset_prod n + lie_hom_of_commutator x := by
  rw [zsmul_eq_mul, ← log_height_int_cast exists_bihomogeneous_coordinates (F := F)]
  exact modular_size_mul_le exists_bihomogeneous_coordinates _ _

theorem height_sum_le_add_card {ι : Type} (s : Finset ι) (g : ι → 𝓞 F) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ i ∈ s, lie_hom_of_commutator (g i) ≤ B) : lie_hom_of_commutator (∑ i ∈ s, g i) ≤ B + s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [lie_hom_map_zero exists_bihomogeneous_coordinates (F := F), hB]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    have h3 := modular_norm_bound exists_bihomogeneous_coordinates (g a) (∑ i ∈ s, g i)
    have h4 : (0 : ℝ) ≤ s.card := Nat.cast_nonneg _
    have h5 : max (lie_hom_of_commutator (g a)) (lie_hom_of_commutator (∑ i ∈ s, g i)) ≤ B + s.card := max_le (by linarith) h2
    push_cast
    linarith

end Laws

theorem field_bound_of_coordinate_bound (exists_bihomogeneous_coordinates : integer_log_size_infinite_place_laws) : number_field_polynomial_condition_49 := by
  intro d
  refine ⟨2 * (d : ℝ) * (primitiveElementConstant_1 d : ℝ) + d, ?_⟩
  intro F _ _ hd x m hm
  obtain ⟨θ, f, Δ, co, hT⟩ := number_field_polynomial_hypothesis_holds_1 F d hd
  have hD : 1 ≤ number_field_log_bound F := one_le_number_field_log_bound_1 exists_bihomogeneous_coordinates
  have hK : lie_hom_of_commutator θ ≤ (primitiveElementConstant_1 d : ℝ) * number_field_log_bound F := hT.hθ
  have hΔ : derivation_finset_prod Δ ≤ (primitiveElementConstant_1 d : ℝ) * number_field_log_bound F := hT.derivation_prod_le_log_bound
  have h_ne_zero_1160 : Δ * m ≠ 0 := mul_ne_zero hT.ne hm
  set q : Fin d → ℤ := fun a => co x a / (Δ * m) with hq
  set y : 𝓞 F := x - (m : 𝓞 F) * ∑ a : Fin d, q a • θ ^ (a : ℕ) with hy
  refine ⟨y, ⟨∑ a : Fin d, q a • θ ^ (a : ℕ), by rw [hy]; ring⟩, ?_⟩
  have key : y * (Δ : 𝓞 F) = ∑ a : Fin d, (co x a % (Δ * m)) • θ ^ (a : ℕ) := by
    have e1 : ∑ a : Fin d, (co x a % (Δ * m)) • θ ^ (a : ℕ) =
        ∑ a : Fin d, co x a • θ ^ (a : ℕ) - ∑ a : Fin d, (Δ * m * q a) • θ ^ (a : ℕ) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [← sub_smul, Int.emod_def]
    have e2 : ∑ a : Fin d, (Δ * m * q a) • θ ^ (a : ℕ) =
        (Δ : 𝓞 F) * ((m : 𝓞 F) * ∑ a : Fin d, q a • θ ^ (a : ℕ)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      simp only [zsmul_eq_mul]
      push_cast
      ring
    rw [e1, ← hT.coord x, e2, hy]
    ring
  have h_ne_zero_829 : (Δ : 𝓞 F) ≠ 0 := Int.cast_ne_zero.mpr hT.ne
  have h1 := commutator_bound_of_mul exists_bihomogeneous_coordinates y h_ne_zero_829
  rw [hd, log_height_int_cast exists_bihomogeneous_coordinates] at h1
  have h_loc_5629 : ∀ a ∈ (Finset.univ : Finset (Fin d)),
      lie_hom_of_commutator ((co x a % (Δ * m)) • θ ^ (a : ℕ)) ≤ derivation_finset_prod Δ + derivation_finset_prod m + d * lie_hom_of_commutator θ := by
    intro a _
    have r1 := modular_norm_add exists_bihomogeneous_coordinates (co x a % (Δ * m)) (θ ^ (a : ℕ))
    have r2 : derivation_finset_prod (co x a % (Δ * m)) ≤ derivation_finset_prod (Δ * m) := by
      apply integer_product_bound_mono
      have hn := Int.emod_nonneg (co x a) h_ne_zero_1160
      have hl := Int.emod_lt (co x a) h_ne_zero_1160
      have : |co x a % (Δ * m)| ≤ |Δ * m| := by rw [abs_of_nonneg hn, ← Int.natCast_natAbs]; exact hl.le
      exact_mod_cast this
    have add_le_mul_add_div := integer_height_mul_le Δ m
    have mul_pow_add_sq_le := height_pow_le_mul exists_bihomogeneous_coordinates θ a
    have polynomial_comparison : (a : ℝ) * lie_hom_of_commutator θ ≤ d * lie_hom_of_commutator θ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast a.isLt.le) (integer_invariant_nonneg exists_bihomogeneous_coordinates θ)
    linarith
  have hB : 0 ≤ derivation_finset_prod Δ + derivation_finset_prod m + d * lie_hom_of_commutator θ := by
    have := arithmetic_product_nonneg Δ; have := arithmetic_product_nonneg m
    have := mul_nonneg (Nat.cast_nonneg d : (0 : ℝ) ≤ d) (integer_invariant_nonneg exists_bihomogeneous_coordinates θ)
    linarith
  have h2 := height_sum_le_add_card exists_bihomogeneous_coordinates Finset.univ _ hB h_loc_5629
  rw [← key, Finset.card_univ, Fintype.card_fin] at h2
  have exists_normalized_moment_derivative : ((d : ℝ) - 1) * derivation_finset_prod Δ ≤ d * derivation_finset_prod Δ := by nlinarith [arithmetic_product_nonneg Δ]
  have h_loc_1026 : (d : ℝ) * derivation_finset_prod Δ ≤ d * ((primitiveElementConstant_1 d : ℝ) * number_field_log_bound F) :=
    mul_le_mul_of_nonneg_left hΔ (Nat.cast_nonneg d)
  have h_loc_16294 : (d : ℝ) * lie_hom_of_commutator θ ≤ d * ((primitiveElementConstant_1 d : ℝ) * number_field_log_bound F) :=
    mul_le_mul_of_nonneg_left hK (Nat.cast_nonneg d)
  have h_loc_20489 : (d : ℝ) ≤ d * number_field_log_bound F := le_mul_of_one_le_right (Nat.cast_nonneg d) hD
  nlinarith

end w_arith.V.is_adapted_family.dedekind_ideal_condition_11
