import P.TorsionPhaseScaleComparison_M39785
import P.PairingEqSum_M79136
import P.MatrixParameterMemLattice_M46261
import P.PrimeLatticeSmulTransfer_M87371

section

section
open ExplicitBounds_1.torsion_conjecture ExplicitBounds_1.ArithmeticLinearAlgebra
open Matrix Module
noncomputable section
namespace ExplicitBounds_1.AbelianVariety_1.dedekind_domain_field_condition_2

variable {K M L : padic_galois_group} [NumberField K] [NumberField M] [NumberField L] {A : ProperIntegralVariety K}
    {e : rational_alg_closure →+* ℂ}
  {ε : ℚ → rational_alg_closure} {g l : ℕ} {X : AlgebraicThetaData M e ε (Fin g)}
    {π : matrix_parameter_space (Fin g) →+ weierstrass_representation_space A} {n ι : Type} [Fintype n]
  [DecidableEq n] [Fintype ι] {W : Matrix n n ℂ} {φ : ι → matrix_parameter_space n →ₗ[ℚ] matrix_parameter_space (Fin g)}

structure PeriodMatrixCompatibility (X : AlgebraicThetaData M e ε (Fin g))
    (π : matrix_parameter_space (Fin g) →+ weierstrass_representation_space A) (W : Matrix n n ℂ)
    (φ : ι → matrix_parameter_space n →ₗ[ℚ] matrix_parameter_space (Fin g)) (l : ℕ) : Prop where
  definable_vector_combination : TorsionUniformization A X π
  sg : is_period_matrix W
  iso : PeriodPairingDecomposition W X.Ω φ l
  exists_theta_mem_mul_with_smul_identity : ∀ x : ι → matrix_parameter_space (Fin g), ∃ a, ∀ i, φ i a = x i
  low : ∀ a, (∀ i, π (φ i a) = 0) → a ∈ prime_matrix_lattice n
  up : ∀ a ∈ prime_matrix_lattice n, ∀ i, π (l • φ i a) = 0

def matrix_embedding_compatibility (ε : ℚ → rational_alg_closure) (π : matrix_parameter_space (Fin g) →+ weierstrass_representation_space A) (φ : ι →
    matrix_parameter_space n →ₗ[ℚ] matrix_parameter_space (Fin g)) (γ : number_field_extension_data_1 K) :
    Prop :=
  extension_data_condition A ε γ ∧ ∃ c : ℕ, c ≠ 0 ∧
    ∀ (N : ℕ) (U : matrix_parameter_space (Fin g) →ₗ[ℚ] matrix_parameter_space (Fin g)), c ∣ N →
    (∀ a, π (N • a) = 0 → γ • π a = π (U a) ∧
      ∀ b, π (N • b) = 0 → γ.1 (ε (matrix_parameter_pairing a b)) = ε (matrix_parameter_pairing (U a) (U b))) →
    ∃ U' : matrix_parameter_space n →ₗ[ℚ] matrix_parameter_space n, (∀ i a, φ i (U' a) = U (φ i a)) ∧
      ∀ a, 8 • a ∈ prime_matrix_lattice n → U' a - a ∈ prime_matrix_lattice n

def place_action_condition {C : Type} [AddCommGroup C] (w : number_field_extension_data_1 K → C → C) (m : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (i : rational_alg_closure →+* PadicAlgCl p) (γ : number_field_extension_data_1 K), m < p →
    is_frobenius_lift_1 i 1 γ.1 →
    ∀ (N : ℕ) y, ¬ p ∣ N → N • y = 0 → w γ y = y

end ExplicitBounds_1.AbelianVariety_1.dedekind_domain_field_condition_2

end

end

section
open ExplicitBounds_1.torsion_conjecture ExplicitBounds_1.ArithmeticLinearAlgebra
open Matrix Module
noncomputable section
namespace ExplicitBounds_1.AbelianVariety_1.dedekind_domain_field_condition_2

variable {K M : padic_galois_group} {A B C : ProperIntegralVariety K} {e : rational_alg_closure →+* ℂ} {ε : ℚ →
    rational_alg_closure} {g : ℕ} {π : matrix_parameter_space (Fin g) →+ weierstrass_representation_space A}
variable {l : ℕ}

theorem period_pairing_comparison {n n' ι : Type} [Fintype n] [DecidableEq n] [Fintype n']
    [DecidableEq n'] [Fintype ι]
    {Ω : Matrix n n ℂ} {Ω' : Matrix n' n' ℂ} {φ : ι → matrix_parameter_space n →ₗ[ℚ] matrix_parameter_space n'} {N : ℕ}
      (h : PeriodPairingDecomposition Ω Ω' φ N)
    (h_mem_2487 : is_period_matrix Ω) (h_loc_12475 : is_period_matrix Ω') :
      ∃ T : ι → period_coordinate_space n → period_coordinate_space n', (∀ i a, T i (geometric_differential a) = geometric_differential (φ i a)) ∧
      ∀ F, period_transformation_law Ω' 1 F → period_transformation_law Ω 1 (fun a => ∏ i, F (T i a)) ∧ ∀ w,
        (∀ i, stable_of_integral_pairing 1 (geometric_differential (φ i w)) F = F) →
        stable_of_integral_pairing 1 (geometric_differential w) (fun a => ∏ i, F (T i a)) = fun a => ∏ i, F (T i a) := by
  choose T hT using fun i => exists_linear_map_geometric_differential (φ i)
  choose A hA using h.lin
  have s : ∀ x y, ∑ i, real_pairing (T i x) (T i y) = real_pairing x y :=
    fun x y => dense_range_geometric_differential.induction_on₂
    (p := fun x y => ∑ i, real_pairing (T i x) (T i y) = real_pairing x y)
    (isClosed_eq (by unfold real_pairing; fun_prop) (by
      unfold real_pairing; fun_prop)) (fun a b => by
      simp only [hT, geometric_pairing_eq]
      exact_mod_cast h.sum a b) x y
  refine ⟨fun i => T i, hT, fun u hu => ⟨period_transformation_law.witt_filtration_finset_prod h_mem_2487 (l := fun _ => 1) (fun _ =>
    h_loc_12475)
    (fun _ => hu) (fun i => (T i).toLinearMap) A (fun i x => dense_range_geometric_differential.induction_on
      (p := fun x => period_vector Ω' (T i x) = A i *ᵥ period_vector Ω x) x
      (isClosed_eq (by unfold period_vector complexify_vector_1; fun_prop) (by
        unfold period_vector complexify_vector_1; fun_prop)) fun a => by
        rw [hT, hA]) (by simpa using s), fun w hw => funext fun x => ?_⟩⟩
  rw [stable_of_integral_pairing, ← s, Complex.ofReal_sum, Finset.mul_sum,
    show ∀ f : ι → ℂ, complex_phase (∑ i, f i) = ∏ i, complex_phase (f i) from fun f => by
      rw [complex_phase, Finset.mul_sum, Complex.exp_sum]; rfl, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  beta_reduce
  rw [map_add, hT]
  exact congrFun (hw i) _

end ExplicitBounds_1.AbelianVariety_1.dedekind_domain_field_condition_2

end

end

section
open ExplicitBounds_1.torsion_conjecture ExplicitBounds_1.ArithmeticLinearAlgebra
open Matrix Module
noncomputable section
namespace ExplicitBounds_1.AbelianVariety_1.dedekind_domain_field_condition_2

variable {K M L : padic_galois_group} [NumberField K] [NumberField M] [NumberField L] {A : ProperIntegralVariety K}
    {e : rational_alg_closure →+* ℂ}
  {ε : ℚ → rational_alg_closure} {g l : ℕ} {X : AlgebraicThetaData M e ε (Fin g)}
    {π : matrix_parameter_space (Fin g) →+ weierstrass_representation_space A} {n ι : Type} [Fintype n]
  [DecidableEq n] [Fintype ι] {W : Matrix n n ℂ} {φ : ι → matrix_parameter_space n →ₗ[ℚ] matrix_parameter_space (Fin g)}

theorem PeriodMatrixCompatibility.exists_equivariant_lattice_map (z : PeriodMatrixCompatibility X π W φ l) :
    ∃ c θ, ComplexThetaRealization e W c ε θ ∧ ∀ γ : number_field_extension_data_1 K, matrix_embedding_compatibility ε π φ γ → ∀ N : ℕ, N ≠ 0 →
      ∃ U, period_operator_condition ε θ γ.1 N U ∧
      ∀ a, N • a ∈ prime_matrix_lattice _ → ∀ i, γ • π (φ i a) = π (φ i (U a)) := by
  classical
  have h := z.definable_vector_combination
  have s := z.sg
  have iso := z.iso
  obtain ⟨d₀, G, y2⟩ :
    ∃ (d : ℂ) (G : matrix_parameter_space n → rational_alg_closure), ∀ a, theta_value_1 W (geometric_differential a) = d * e (G a) :=
    let ⟨_, _, d, _, _, k⟩ := iso.theta_value_residue_sum s X.dyadic_quadratic_valuation_bound
    ⟨d, _, k⟩
  obtain ⟨β, hβ⟩ := exists_nonzero_residue_sum ⟨s, X.dyadic_quadratic_valuation_bound.ex, y2⟩ 0
  have evr_100 := nsmul_residue_mem_lattice two_ne_zero β
  generalize matrix_parameter_of_residues β = b at evr_100 hβ
  have symmetric_shear_conjugation : G b ≠ 0 := fun z => hβ (by simp [algebraic_matrix_pairing, z])
  obtain ⟨c, θ, dyadic_quadratic_valuation_bound, h_le_4518⟩ : ∃ c θ, ComplexThetaRealization e W c ε θ ∧ θ b = 1 :=
    ⟨d₀ * e (G b), fun a => G a / G b,
    ⟨s, X.dyadic_quadratic_valuation_bound.ex, fun a => by rw [y2, mul_assoc, ← map_mul, mul_div_cancel₀ _ symmetric_shear_conjugation]⟩, div_self symmetric_shear_conjugation⟩
  have c0 := left_ne_zero_of_mul (exists_nonzero_residue_sum dyadic_quadratic_valuation_bound 0).choose_spec
  have t' : EvenMatrixThetaRelations 2 ε θ := EvenMatrixThetaRelations.matrix_bound_of_split_map e.injective (RingHom.id _) c0 (by
    convert even_theta_relations s two_ne_zero using 2
    exacts [dyadic_quadratic_valuation_bound.ex _, (dyadic_quadratic_valuation_bound.exists_rational_intertwiner_of_weight_vanishing _).symm])
  obtain ⟨R, r₁, r₂⟩ := period_pairing_comparison iso s X.dyadic_quadratic_valuation_bound.sg
  refine ⟨c, θ, dyadic_quadratic_valuation_bound, fun γ ⟨f, k, com_109, hk⟩ N is_compatible_lie_extension => ?_⟩
  have : Countable rational_alg_closure := Cardinal.mk_le_aleph0_iff.1 (by
    have : Algebra.IsAlgebraic ℚ rational_alg_closure := AlgebraicClosure.isAlgebraic ℚ
    exact (Algebra.IsAlgebraic.cardinalMk_le_max ℚ rational_alg_closure).trans (by simp))
  obtain ⟨σ, hσ⟩ := exists_aut_mapping_embeddings e (e.comp (γ.1 : rational_alg_closure →+* rational_alg_closure))
  replace hσ : ∀ x, σ (e x) = e (γ.1 x) := hσ
  obtain ⟨F, f₁, f₂, f₃⟩ := h.period_condition_of_matrix_bound f
  have analytic_at_of_local_condition := iso.ne
  obtain ⟨J, blo_104⟩ : ∃ J, J = 16 * l * N := ⟨_, rfl⟩
  obtain ⟨U, d, hU⟩ := f₃ (k * (l * J)) (by rw [blo_104]; positivity)
  obtain ⟨U', pu, fx⟩ := hk _ U (dvd_mul_right _ _) fun a m => ⟨(hU a m).1, (hU a m).2.2⟩
  have lv : ∀ a, J • a ∈ prime_matrix_lattice _ → ∀ i, π ((k * (l * J)) • φ i a) = 0 := fun a m i => by
    rw [mul_smul, map_nsmul, mul_smul, ← map_nsmul (φ i),
      show π (l • φ i _) = 0 from z.up _ m i, smul_zero]
  have ul : ∀ a ∈ prime_matrix_lattice _, U' a ∈ prime_matrix_lattice _ :=
    fun a m => by simpa using add_mem (fx a (nsmul_mem m 8)) m
  have eval_sum_smul_basis := map_sum_eq_prod t' (Finset.univ : Finset ι)
  have sg : ∀ a, J • a ∈ prime_matrix_lattice _ → ∀ a', J • a' ∈ prime_matrix_lattice _ →
    γ.1 (ε (matrix_parameter_pairing a a')) = ε (matrix_parameter_pairing (U' a) (U' a')) :=
    fun a m a' m' => by
      rw [← iso.sum, ← iso.sum (U' a), eval_sum_smul_basis, eval_sum_smul_basis, map_prod]
      exact Finset.prod_congr rfl fun i _ => by
        rw [pu, pu, (hU _ (lv a m i)).2.2 _ (lv a' m' i)]
  obtain ⟨V', hV⟩ := exists_linear_map_geometric_differential U'
  have m0 : 16 * l ≠ 0 := by positivity
  have := NeZero.mk m0
  have partial_derivative_relations : ∀ x, ∃ a ∈ prime_matrix_lattice n, geometric_differential a = period_lattice_vector x := fun x =>
    (exists_differential_of_admissible_periods (period_lattice_vector_condition x)).imp fun a k =>
      ⟨mem_period_kernel_iff.2 ⟨x, k⟩, k⟩
  have lift_residue_coordinates_2 : 16 * l ∣ J := blo_104 ▸ dvd_mul_right _ _
  obtain ⟨d', hd⟩ := even_period_transformation_comparison (σ := σ) (m := 16 * l) s s ⟨8 * l, by
    ring⟩ (r₂ _ X.dyadic_quadratic_valuation_bound.sg.period_matrix_level_one).1
    (r₂ F f₁).1 (by
      obtain ⟨β, k⟩ := exists_nonzero_residue_sum X.dyadic_quadratic_valuation_bound 0
      obtain ⟨a, ha⟩ := z.exists_theta_mem_mul_with_smul_identity fun _ => matrix_parameter_of_residues β
      refine Function.ne_iff.2 ⟨geometric_differential a, Finset.prod_ne_zero_iff.2 fun i _ => ?_⟩
      rw [r₁, ha, X.dyadic_quadratic_valuation_bound.exists_rational_intertwiner_of_weight_vanishing]
      intro o
      refine k ?_
      rw [algebraic_matrix_pairing, map_mul, mul_left_comm, zero_add, o, mul_zero])
    (fun x => by
      obtain ⟨a, m, q⟩ := partial_derivative_relations x
      rw [← q, ← geometric_differential_smul_1]
      refine (r₂ _ X.dyadic_quadratic_valuation_bound.sg.period_matrix_level_one).2 _ fun i => ?_
      obtain ⟨y, p⟩ := mem_period_kernel_iff.1 (nsmul_mem (iso.den i a m) 8)
      rw [map_nsmul, show 16 * l = 2 * (8 * l) by
        ring, mul_smul, geometric_differential_smul_1, mul_smul, p]
      exact theta_double_period X.dyadic_quadratic_valuation_bound.sg y)
    (fun x => by
      obtain ⟨a, m, q⟩ := partial_derivative_relations x
      rw [← q, ← geometric_differential_smul_1]
      refine (r₂ F f₁).2 _ fun i => ?_
      rw [map_nsmul, mul_smul]
      exact f₂ _ (z.up a m i))
    V'.toLinearMap (((prime_matrix_lattice _).comap (nsmulAddMonoidHom J)).map
      period_coordinate_map.toAddMonoidHom)
    (c := ∏ _i : ι, σ X.c * d)
    (fun x => by
      obtain ⟨a, m, q⟩ := partial_derivative_relations x
      obtain ⟨a, rfl⟩ := exists_smul_eq_1 two_ne_zero a
      obtain ⟨y, p⟩ :=
        mem_period_kernel_iff.1 (fx a (smul_mem_prime_lattice_of_dvd (by
          decide) m))
      refine ⟨y, ?_⟩
      rw [period_lattice_vector_add, period_lattice_vector_zsmul, ← p, ← q, Int.cast_ofNat,
        ← Nat.cast_ofNat (R := ℝ), ← geometric_differential_smul_1,
        ← geometric_differential_add, smul_sub, add_sub_cancel, ← map_nsmul]
      exact hV _)
    (fun x x' p => by
      obtain ⟨a, m, q⟩ := partial_derivative_relations x
      obtain ⟨a', m', q'⟩ := partial_derivative_relations x'
      obtain ⟨a, rfl⟩ := exists_smul_eq_1 m0 a
      rw [← q, ← q', ← geometric_differential_smul_1] at p
      obtain rfl : U' a = a' := nsmul_right_injective m0
        ((map_nsmul U' _ _).symm.trans (geometric_differential_injective ((hV _).symm.trans p)))
      obtain ⟨y, o⟩ :=
        mem_period_kernel_iff.1 (mem_prime_lattice_of_integral_pairing
        (a := a) fun w n => by
        obtain ⟨j, hj⟩ := lattice_pairing_integral_1 m' (ul w n)
        have u := congrArg (fun t => t * t) (sg a (smul_mem_prime_lattice_of_dvd lift_residue_coordinates_2 m) w
          (nsmul_mem n _))
        beta_reduce at u
        rw [← map_mul, ← t'.add, ← t'.add, hj, ← two_mul (j : ℚ), character_two_mul_1 t',
          map_eq_one_iff _
          γ.1.injective] at u
        obtain ⟨i, hi⟩ := integer_of_phase_two_mul_eq_one (r := (matrix_parameter_pairing a w : ℚ)) (by
          rw [← map_one e, ← u, dyadic_quadratic_valuation_bound.ex]
          push_cast
          rw [two_mul])
        exact ⟨i, by exact_mod_cast hi⟩)
      exact ⟨y, by rw [← q, geometric_differential_smul_1, o]⟩)
    (by
      rintro _ ⟨a, m, rfl⟩
      change σ (∏ i, theta_value_1 X.Ω (R i (geometric_differential a))) = _ * ∏ i, F (R i (V' (geometric_differential a)))
      rw [hV, map_prod, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => by
        rw [r₁, r₁, X.dyadic_quadratic_valuation_bound.exists_rational_intertwiner_of_weight_vanishing, map_mul, hσ, (hU _ (lv a m i)).2.1, pu, mul_assoc])
    (by
      rintro _ ⟨a, m, rfl⟩ _ ⟨a', m', rfl⟩
      change σ (complex_phase (real_pairing (geometric_differential a) (geometric_differential a'))) = complex_phase
        (real_pairing (V' (geometric_differential a)) (V' (geometric_differential a')))
      rw [hV, hV, geometric_pairing_eq, geometric_pairing_eq, Complex.ofReal_ratCast,
        Complex.ofReal_ratCast, ← dyadic_quadratic_valuation_bound.ex, ← dyadic_quadratic_valuation_bound.ex,
        hσ, sg a m a' m'])
    (fun x => (partial_derivative_relations x).imp fun a k => ⟨nsmul_mem k.1 J, k.2⟩)
    fun β => ⟨matrix_parameter_of_residues β,
      smul_mem_prime_lattice_of_dvd lift_residue_coordinates_2 (nsmul_residue_mem_lattice m0 β),
      geometric_differential_of_residues β⟩
  have key : ∀ a, J • a ∈ prime_matrix_lattice _ → σ c * e (γ.1 (θ a)) = d' * c * e (θ (U' a)) :=
    fun a m => by
    have : σ (theta_value_1 W (geometric_differential a)) = d' * theta_value_1 W (V' (geometric_differential a)) :=
      hd _ ⟨a, m, rfl⟩
    rwa [hV, dyadic_quadratic_valuation_bound.exists_rational_intertwiner_of_weight_vanishing, dyadic_quadratic_valuation_bound.exists_rational_intertwiner_of_weight_vanishing, map_mul, hσ, ← mul_assoc] at this
  have com_109 := key b (smul_mem_prime_lattice_of_dvd (Dvd.dvd.trans ⟨8 * l, by ring⟩ lift_residue_coordinates_2) evr_100)
  obtain ⟨w, tez_100, twm_100, analytic_tensor_entry⟩ := exists_lattice_translation t' two_ne_zero fx evr_100
  rw [twm_100, t'.eve_101 b w tez_100, analytic_tensor_entry, h_le_4518, one_mul, map_one, map_one, mul_one, mul_one] at com_109
  have up : ∀ {a : matrix_parameter_space n}, N • a ∈ prime_matrix_lattice _ → J • a ∈ prime_matrix_lattice _ :=
    smul_mem_prime_lattice_of_dvd (blo_104 ▸ dvd_mul_left _ _)
  refine ⟨U', ⟨ul, fun a m => ⟨e.injective (mul_left_cancel₀ ((_root_.map_ne_zero σ).2 c0) ?_),
    fun a' m' => sg a (up m) a' (up m')⟩⟩, fun a m i => (hU _ (lv a (up m) i)).1.trans
      (congrArg π (pu i a).symm)⟩
  rw [key a (up m), com_109]

end ExplicitBounds_1.AbelianVariety_1.dedekind_domain_field_condition_2

end

end

section
open ExplicitBounds_1.torsion_conjecture ExplicitBounds_1.ArithmeticLinearAlgebra
open Matrix Module
noncomputable section
namespace ExplicitBounds_1.AbelianVariety_1.dedekind_domain_field_condition_2

variable {K M L : padic_galois_group} [NumberField K] [NumberField M] [NumberField L] {A : ProperIntegralVariety K}
    {e : rational_alg_closure →+* ℂ}
  {ε : ℚ → rational_alg_closure} {g l : ℕ} {X : AlgebraicThetaData M e ε (Fin g)}
    {π : matrix_parameter_space (Fin g) →+ weierstrass_representation_space A} {n ι : Type} [Fintype n]
  [DecidableEq n] [Fintype ι] {W : Matrix n n ℂ} {φ : ι → matrix_parameter_space n →ₗ[ℚ] matrix_parameter_space (Fin g)}
omit [NumberField K] [NumberField M]

theorem TorsionUniformization.period_compatibility_of_lattice (h : TorsionUniformization A X π) (analytic_at_of_local_condition : l ≠ 0)
    (k : ∀ a ∈ prime_matrix_lattice _, π (l • a) = 0) :
    PeriodMatrixCompatibility X π X.Ω (fun _ : Unit => .id) l :=
  ⟨h, X.dyadic_quadratic_valuation_bound.sg, ⟨fun _ => identity_pairing_compatible, by simp, analytic_at_of_local_condition, fun _ _ q => nsmul_mem q _⟩,
    fun x => ⟨x (), fun _ => rfl⟩, fun _ q => h.ker.1 (q ()), fun a q _ => k a q⟩

theorem TorsionUniformization.compatibility_of_fixes_torsion (h : TorsionUniformization A X π) (analytic_at_of_local_condition : l ≠ 0)
    (k : ∀ a ∈ prime_matrix_lattice _, π (l • a) = 0) {γ : number_field_extension_data_1 K}
    (r : γ.1 (ε (1 / 8)) = ε (1 / 8)) (f : ∀ P : weierstrass_representation_space A, (8 * l) • P = 0 → γ • P = P) :
    matrix_embedding_compatibility ε π (fun _ : Unit => .id) γ := by
  refine ⟨⟨fun P q => f P (by rw [mul_comm, mul_smul, q, smul_zero]), r⟩, 8 * l, by positivity,
    fun N U ⟨d, hd⟩ u => ⟨U, fun _ _ => rfl, fun a q => h.ker.1 ?_⟩⟩
  have : (8 * l) • π a = 0 := by rw [← map_nsmul, mul_comm, mul_smul, k _ q]
  rw [AddMonoidHom.mem_ker, map_sub, ← (u a (by
    rw [map_nsmul, hd, mul_comm, mul_smul, this, smul_zero])).1, f _ this, sub_self]

end ExplicitBounds_1.AbelianVariety_1.dedekind_domain_field_condition_2

end

end

section
open ExplicitBounds_1.SchemeDifferential_1 ExplicitBounds_1.torsion_conjecture ExplicitBounds_1.ArithmeticLinearAlgebra
open Matrix Module
noncomputable section
namespace ExplicitBounds_1.AbelianVariety_1.dedekind_domain_field_condition_2

variable {K M : padic_galois_group} {A : ProperIntegralVariety K} {e : rational_alg_closure →+* ℂ} {ε : ℚ →
    rational_alg_closure} {g : ℕ} {X : AlgebraicThetaData M e ε (Fin g)}
  {π : matrix_parameter_space (Fin g) →+ weierstrass_representation_space A} {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n']
    [DecidableEq n']

theorem exists_symplectic_lattice_comparison_2 {L : AddSubgroup (matrix_parameter_space n)} (h : L ≤ prime_matrix_lattice n) {m : ℕ}
    (m0 : m ≠ 0)
    (k : ∀ a ∈ prime_matrix_lattice n, m • a ∈ L) : ∃ T l, SymplecticLatticeComparison L T l ∧
      ∃ i, ∀ a, T.symm (sigma_matrix_inclusion (m := fun _ : Fin 8 => n) i a) ∈ prime_matrix_lattice _ → a ∈ L := by
  obtain ⟨A, s, a₁, a₂, e⟩ := exists_four_square_similitude m0
  let σ : Fin 4 ⊕ Fin 4 ≃ Fin 8 := finSumFinEquiv
  let p : matrix_parameter_space (matrix_index_space_1 n) →ₗ[ℚ] Fin 4 → matrix_parameter_space n :=
    LinearMap.pi fun i => sigma_block_projection (σ (.inl i))
  let q : matrix_parameter_space (matrix_index_space_1 n) →ₗ[ℚ] Fin 4 → matrix_parameter_space n :=
    LinearMap.pi fun i => sigma_block_projection (σ (.inr i))
  have all : ∀ {P : matrix_parameter_space n → Prop} {a : matrix_parameter_space (matrix_index_space_1 n)}, (∀ i, P (p a i)) →
    (∀ i, P (q a i)) →
      ∀ i, P (sigma_block_projection i a) := fun h₁ h₂ i => by
    obtain ⟨i | i, rfl⟩ := σ.surjective i
    exacts [h₁ i, h₂ i]
  have exists_injective_matrix_extension : ∀ u v, ∃ a, p a = u ∧ q a = v := fun u v =>
    ⟨sigma_matrix_parameter fun i => Sum.elim u v (σ.symm i), funext fun i => congrArg (Sum.elim u v)
      (σ.symm_apply_apply (.inl i)), funext fun i => congrArg (Sum.elim u v)
      (σ.symm_apply_apply (.inr i))⟩
  have sp : ∀ a b, matrix_parameter_pairing a b = fourfold_matrix_pairing (p a) (p b) + fourfold_matrix_pairing (q a) (q b) :=
    fun a b => by
    rw [pairing_eq_sum_blocks, ← σ.sum_comp, Fintype.sum_sum_type, pairing_eq_sum,
      pairing_eq_sum]
    rfl
  let r := q - four_tuple_matrix_action A ∘ₗ p
  let L' : AddSubgroup (matrix_parameter_space (matrix_index_space_1 n)) :=
    { carrier := {a | (∀ i, p a i ∈ period_subgroup_transform L) ∧ ∀ i, r a i ∈ L}
      zero_mem' := by
        rw [Set.mem_ofPred_eq, map_zero, map_zero]
        exact ⟨fun _ => zero_mem _, fun _ => zero_mem _⟩
      add_mem' := fun x y => by
        rw [Set.mem_ofPred_eq, map_add, map_add]
        exact ⟨fun i => add_mem (x.1 i) (y.1 i), fun i => add_mem (x.2 i) (y.2 i)⟩
      neg_mem' := fun x => by
        rw [Set.mem_ofPred_eq, map_neg, map_neg]
        exact ⟨fun i => neg_mem (x.1 i), fun i => neg_mem (x.2 i)⟩ }
  have le : L ≤ period_subgroup_transform L :=
    fun a p b q => lattice_pairing_integral (h p) (h q)
  have low : ∀ a, (∀ i, sigma_block_projection i a ∈ L) → a ∈ L' := fun a x =>
    ⟨fun i => le (x _), fun i => sub_mem (x _) (four_tuple_action_mem A (u := p a) (fun i => x _) i)⟩
  have up : ∀ a ∈ L', ∀ i, m • sigma_block_projection i a ∈ prime_matrix_lattice n := fun a x =>
    all (P := fun y => m • y ∈ prime_matrix_lattice n) (fun i =>
      nsmul_mem_prime_lattice_1 k (x.1 i)) fun i =>
        nsmul_mem_prime_lattice_1 k (by
      have := add_mem (le (x.2 i)) (four_tuple_action_mem A x.1 i)
      exact sub_add_cancel (q a i) _ ▸ this)
  have st : SelfDualPeriodLattice (M := ⊥) 1 m L' :=
    ⟨m0, fun a => (lattice_membership_of_four_square_similitude h m0 k a₁ a₂ e (p a) (q a)).trans
      ⟨fun x b y => sp a b ▸ x _ _ y.1 y.2, fun x u v y₁ y₂ => by
        obtain ⟨b, rfl, rfl⟩ := exists_injective_matrix_extension u v
        exact sp a b ▸ x b ⟨y₁, y₂⟩⟩,
    fun a x => mem_prime_lattice_iff_blocks.2 fun i => map_nsmul (sigma_block_projection i) m a ▸ up a x i,
      fun g a a' x y => by
      have := mem_prime_lattice_iff_blocks.1 (QuotientAddGroup.eq_iff_sub_mem.1 x)
      have := sub_mem y (low (m • (a - a')) fun i =>
        map_nsmul (sigma_block_projection i) m (a - a') ▸ k _ (this i))
      rwa [smul_sub, sub_sub_cancel] at this⟩
  have : NumberField (⊥ : padic_galois_group) :=
    { to_finiteDimensional :=
      (inferInstance : FiniteDimensional ℚ (⊥ : IntermediateField ℚ rational_alg_closure)) }
  obtain ⟨T, t₁, t₂⟩ := st.exists_isometry_of_self_dual_lattice
  refine ⟨T, m * m, ⟨t₁, mul_ne_zero m0 m0, fun a x => (t₂ a).1 (low _ x), fun a x i =>
    mul_smul m m (sigma_block_projection i (T a)) ▸ k _ (up _ ((t₂ a).2 x) i), fun y y₁ y₂ a x => (t₂ _).1 ?_⟩,
    σ (.inr 0), fun a x => ?_⟩
  swap
  · have := ((t₂ _).2 x).2 0
    rw [T.apply_symm_apply] at this
    change sigma_block_projection (n := fun _ : Fin 8 => n) _ _ - four_tuple_matrix_action A (p _) 0 ∈ L at this
    rwa [show p _ = 0 from funext fun i => (project_block_inclusion _ _ _).trans
      (Pi.single_eq_of_ne (σ.injective.ne Sum.inl_ne_inr) _), map_zero, project_block_inclusion,
        Pi.single_eq_same,
      Pi.zero_apply, sub_zero] at this
  rw [T.apply_symm_apply]
  have x' := (t₂ a).2 x
  refine ⟨fun i => y₂ _ (x'.1 i), fun i => ?_⟩
  convert y₁ _ (x'.2 i) using 1
  change _ - four_tuple_matrix_action A _ i = y (_ - four_tuple_matrix_action A _ i)
  rw [map_sub, four_tuple_matrix_action_apply, four_tuple_matrix_action_apply, map_sum]
  simp only [map_zsmul]
  rfl

theorem matrix_parameter_reindex_compatible (q : n ≃ n') (W : Matrix n' n' ℂ) :
    matrix_parameter_map_compatible W (W.submatrix q q) (matrix_parameter_map q) :=
  ⟨(1 : Matrix n' n' ℂ).submatrix q (Equiv.refl _), fun a =>
    (period_vector_submatrix q W (geometric_differential a)).trans (by
    rw [submatrix_mulVec_equiv, one_mulVec]; rfl)⟩

end ExplicitBounds_1.AbelianVariety_1.dedekind_domain_field_condition_2

end

end

end

section

open ExplicitBounds_1.AbelianVariety_1 ExplicitBounds_1.torsion_conjecture ExplicitBounds_1.ArithmeticLinearAlgebra
namespace ExplicitBounds_1.IdealMatrices

open Matrix Module IntermediateField

variable {K M L : padic_galois_group} [NumberField K] [NumberField M] [NumberField L]

theorem torsion_action_of_finite_stabilizer {C : Type} [AddCommGroup C] (w : number_field_extension_data_1 K →* AddMonoid.End C)
    {N c : ℕ}
    (hf : {y : C | N • y = 0}.Finite) (hc : {y : C | N • y = 0}.ncard ≤ c)
    (ho : ∃ S : Finset rational_alg_closure, ∀ γ : number_field_extension_data_1 K, (∀ z ∈ S, γ.1 z = z) → ∀ y, N • y = 0 →
      w γ y = y) :
    ∃ (L : padic_galois_group) (_ : NumberField L), K ≤ L ∧ finrank ℚ L ≤ c.factorial * finrank ℚ K ∧
      ∀ γ : number_field_extension_data_1 K, (∀ z ∈ L, γ.1 z = z) ↔ ∀ y, N • y = 0 → w γ y = y := by
  have : IsAlgClosure ℚ rational_alg_closure := ⟨inferInstance, AlgebraicClosure.isAlgebraic ℚ⟩
  have : IsGalois ℚ rational_alg_closure := IsAlgClosure.isGalois ℚ rational_alg_closure
  obtain ⟨G, -, h2, h3, h4⟩ := dedekind_domain_field_condition_2.exists_normal_subgroup_index_le w hf hc
  have h1 : galois_subgroup_condition G := ho.imp fun S k γ q => (h4 γ).2 (k γ q)
  have h5 : finrank ℚ (fixedField (G.map (galois_restriction_hom K))) = G.index * finrank ℚ K := by
    rw [finrank_eq_fixingSubgroup_index, fixing_subgroup_fixed_field_map h1,
      Subgroup.index_map_of_injective _ (padic_galois_map_injective K),
        range_eq_fixing_subgroup, ← finrank_eq_fixingSubgroup_index]
  refine ⟨fixedField (G.map (galois_restriction_hom K)),
    @NumberField.mk _ _ inferInstance (.of_finrank_pos
    (h5 ▸ Nat.mul_pos h2.bot_lt finrank_pos)), fun z hz => (mem_fixedField_iff _ _).2 ?_,
    h5 ▸ Nat.mul_le_mul_right _ h3, fun γ => Iff.trans ?_ (h4 γ)⟩
  · rintro _ ⟨g, -, rfl⟩
    exact g.2 z hz
  refine (IntermediateField.mem_fixingSubgroup_iff _ (galois_restriction_hom K γ)).symm.trans ?_
  rw [fixing_subgroup_fixed_field_map h1,
    Subgroup.mem_map_iff_mem (padic_galois_map_injective K)]

theorem exi_133 {ζ : rational_alg_closure} {N : ℕ} (hN : N ≠ 0) (hζ : ζ ^ N = 1) :
    ∃ (L : padic_galois_group) (_ : NumberField L), K ≤ L ∧ ζ ∈ L ∧ finrank ℚ L ≤ finrank ℚ K * N ∧
      ∀ γ : number_field_extension_data_1 K, γ.1 ζ = ζ → ∀ z ∈ L, γ.1 z = z := by
  have hi : IsIntegral ℚ ζ := .of_pow hN.bot_lt (hζ ▸ isIntegral_one)
  have := adjoin.finiteDimensional hi
  refine ⟨K ⊔ ℚ⟮ζ⟯, {}, le_sup_left, (le_sup_right : ℚ⟮ζ⟯ ≤ _) (mem_adjoin_simple_self ℚ ζ),
    (finrank_sup_le _ _).trans (Nat.mul_le_mul_left _ ?_), fun γ h z hz => ?_⟩
  · rw [adjoin.finrank hi]
    exact (Polynomial.natDegree_le_natDegree (minpoly.min ℚ ζ (Polynomial.monic_X_pow_sub_C 1 hN)
      (by simp [hζ]))).trans Polynomial.natDegree_X_pow_sub_C.le
  have : K ⊔ ℚ⟮ζ⟯ ≤ ((γ.1 : rational_alg_closure →+* rational_alg_closure).eqLocusField
    (RingHom.id rational_alg_closure)).toIntermediateField
      fun q => SubfieldClass.ratCast_mem _ q := sup_le γ.2 (adjoin_simple_le_iff.2 h)
  exact this hz

variable {A : ProperIntegralVariety K} {e : rational_alg_closure →+* ℂ} {ε : ℚ →
    rational_alg_closure} {g l : ℕ} {X : AlgebraicThetaData M e ε (Fin g)}
  {π : matrix_parameter_space (Fin g) →+ weierstrass_representation_space A} {n ι : Type} [Fintype n] [DecidableEq n] [Fintype ι]
    {W : Matrix n n ℂ}
  {φ : ι → matrix_parameter_space n →ₗ[ℚ] matrix_parameter_space (Fin g)}

theorem exists_prime_of_period_matrix_compatibility (z : dedekind_domain_field_condition_2.PeriodMatrixCompatibility X π W φ l) (le : K ≤ L)
    (f : ∀ γ : number_field_extension_data_1 L, dedekind_domain_field_condition_2.matrix_embedding_compatibility ε π φ (torsion_conjecture.exists_algebraically_closed_lift le γ)) :
    ∃ Y : AlgebraicThetaData L e ε n, Y.Ω = W ∧ ∀ (γ : number_field_extension_data_1 L) (p : ℕ), p.Prime →
      (∀ (N : ℕ) (P : weierstrass_representation_space A), ¬ p ∣ N → N • P = 0 → torsion_conjecture.exists_algebraically_closed_lift le γ • P = P) → ∀ N,
        ¬ p ∣ N → quotient_action_bound Y.Φ γ N := by
  classical
  obtain ⟨c, θ, dyadic_quadratic_valuation_bound, law⟩ := z.exists_equivariant_lattice_map
  let w : number_field_extension_data_1 L →* AddMonoid.End (weierstrass_representation_space A) :=
    (DistribMulAction.toAddMonoidEnd (number_field_extension_data_1 K) (weierstrass_representation_space A)).comp (torsion_conjecture.exists_algebraically_closed_lift le)
  let ρ : ι → matrix_parameter_space n →+ weierstrass_representation_space A := fun i => π.comp (φ i).toAddMonoidHom
  have t : ∀ γ a, ∃ a', ∀ i, w γ (ρ i a) = ρ i a' := fun γ a => by
    obtain ⟨N, is_compatible_lie_extension, hN⟩ := exists_nonzero_smul_mem_matrix_set a
    obtain ⟨U, -, u⟩ := law _ (f γ) N is_compatible_lie_extension
    exact ⟨U a, u a hN⟩
  have low : ∀ a, (∀ i, ρ i a = 0) → a ∈ prime_matrix_lattice n := z.low
  have up : ∀ a ∈ prime_matrix_lattice n, ∀ i, l • ρ i a = 0 :=
    fun a ha i => (map_nsmul π _ _).symm.trans (z.up a ha i)
  obtain ⟨Φ, hΦ⟩ := dedekind_domain_field_condition_2.exists_equivariant_lattice_map_1 w ρ (prime_matrix_lattice n) low t fun γ a ha => by
    obtain ⟨U, v, u⟩ := law _ (f γ) 1 one_ne_zero
    exact ⟨U a, v.1 a ha, u a (by rwa [one_smul])⟩
  obtain ⟨k, d, hd, exists_monic_division_degree_bound⟩ := exists_coprime_mul_pow_divisible (r := 2) l z.iso.ne
  have fx : ∀ γ : number_field_extension_data_1 L, (∀ (j : ℕ) (P : weierstrass_representation_space A), 2 ^ j • P = 0 →
    torsion_conjecture.exists_algebraically_closed_lift le γ • P = P) →
      ∀ j, quotient_action_bound Φ γ (2 ^ j) := fun γ q j y hy => by
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    refine sub_eq_zero.1 (dedekind_domain_field_condition_2.eq_zero_of_odd_and_two_power_torsion (j := j) hd ?_ (by
      rw [smul_sub, ← map_nsmul, hy]; simp))
    rw [smul_sub, ← map_nsmul, ← QuotientAddGroup.mk_nsmul, sub_eq_zero]
    refine hΦ γ _ _ fun i => q (k + j) _ ?_
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at hy
    obtain ⟨s, hs⟩ := exists_monic_division_degree_bound
    have := up _ hy i
    rw [map_nsmul] at this
    rw [map_nsmul, smul_smul, pow_add, mul_right_comm, mul_comm _ d, hs, mul_comm l, mul_smul,
      mul_smul, this, smul_zero]
  have measure_estimate_of_continuous_graph : AlgebraicPeriodLaws ε θ Φ := by
    refine theta_action_of_fixed_torsion dyadic_quadratic_valuation_bound ⟨fun γ N is_compatible_lie_extension => ?_, fun N is_compatible_lie_extension => ?_⟩ ?_
    · obtain ⟨U, v, u⟩ := law _ (f γ) N is_compatible_lie_extension
      exact ⟨U, v, fun a ha => hΦ γ _ _ (u a ha)⟩
    · choose S hS using fun x : paired_residue_indices n N × ι =>
        exists_finite_point_stabilizer_support (ρ x.2 (matrix_parameter_of_residues x.1))
      refine ⟨Finset.univ.biUnion S, fun γ q y hy => ?_⟩
      obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
      rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at hy
      obtain ⟨b, hb⟩ := exists_residue_pair_mod_lattice is_compatible_lie_extension hy
      rw [QuotientAddGroup.eq_iff_sub_mem.2 hb]
      exact hΦ γ _ _ fun i => hS (b, i) (torsion_conjecture.exists_algebraically_closed_lift le γ) fun x hx =>
        q x (Finset.mem_biUnion.2 ⟨_, Finset.mem_univ _, hx⟩)
    · exact z.definable_vector_combination.exists_level_fixing_two_primary_torsion.imp fun m hm γ i => fx γ (hm _ i)
  refine ⟨⟨θ, Φ, W, c, measure_estimate_of_continuous_graph, dyadic_quadratic_valuation_bound⟩, rfl, fun γ p pp u N nd y hy => ?_⟩
  obtain ⟨s, l', q, e₁⟩ := Nat.exists_eq_pow_mul_and_not_dvd z.iso.ne p pp.ne_one
  obtain ⟨x, v, e₂⟩ := Nat.isCoprime_iff_coprime.2 ((pp.coprime_iff_not_dvd.2 nd).pow_left s)
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
  have e₃ : (a : matrix_parameter_space n ⧸ prime_matrix_lattice n) = x • (p ^ s • a : matrix_parameter_space n) := by
    rw [QuotientAddGroup.mk_nsmul, ← add_zero (x • _), ← smul_zero v, ← hy, ← natCast_zsmul,
      ← natCast_zsmul, smul_smul, smul_smul, ← add_smul, e₂, one_smul]
  change Φ γ _ = _
  rw [e₃, map_zsmul]
  refine congrArg _ (hΦ γ _ _ fun j => u (l' * N) _
    (fun r => (pp.dvd_mul.1 r).elim q nd) ?_)
  have := up _ ((QuotientAddGroup.eq_zero_iff (N • a)).1 hy) j
  rw [map_nsmul, smul_smul] at this
  rw [map_nsmul, smul_smul, mul_comm, ← mul_assoc, ← e₁, this]

end ExplicitBounds_1.IdealMatrices

end
