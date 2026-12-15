import Mathlib.NumberTheory.Height.MvPolynomial
import P.IsAlgebraicPrimeFieldImage_M08769
import P.ExistsBoundedCounterexampleCondition_M82821
import P.ThetaScaleNeZero_M91597

section
open ExplicitBounds_1.torsion_conjecture
open Module Matrix
noncomputable section
namespace ExplicitBounds_1.ArithmeticLinearAlgebra.operator_compatibility

variable {n : Type} [Fintype n] [DecidableEq n] {k : Type} [Field k] {g r : ℕ} {E : ℚ → k}
  {θ θ' : matrix_parameter_space n → k} {a a' b b' : matrix_parameter_space n}

theorem quartic_relations_of_theta_realization {e : rational_alg_closure →+* ℂ} {Ω c} {E : ℚ →
    rational_alg_closure} {θ : matrix_parameter_space n → rational_alg_closure} (h : ComplexThetaRealization e Ω c E θ) :
    QuarticThetaRelations E θ :=
  ⟨EvenMatrixThetaRelations.matrix_bound_of_split_map e.injective (RingHom.id _) (theta_scale_ne_zero h) (by
    simpa only [h.ex, ← h.exists_rational_intertwiner_of_weight_vanishing] using even_theta_relations h.sg (r := 2) two_ne_zero),
      theta_product_sum_identity h⟩

theorem QuarticThetaRelations.map {R k' : Type} [CommRing R] [Field k'] {f : R →+* k}
    (i : Function.Injective f)
    (φ : R →+* k') {E : ℚ → R} {θ : matrix_parameter_space n → R} {c : k} (c₀ : c ≠ 0)
    (h : QuarticThetaRelations (fun t => f (E t)) fun a => c * f (θ a)) :
      QuarticThetaRelations (fun t => φ (E t)) fun a => φ (θ a) := by
  refine ⟨EvenMatrixThetaRelations.matrix_bound_of_split_map i φ c₀ h.affine_map_intertwines, fun a => ?_⟩
  have : (2 : R) ^ Fintype.card n * ∏ i, θ (a i - (2 : ℚ)⁻¹ • ∑ j, a j) =
      ∑ b : paired_residue_indices n 2, E (matrix_parameter_pairing (matrix_parameter_of_residues b) (∑ j, a j)) * ∏ i,
        θ (a i + matrix_parameter_of_residues b) :=
    i (mul_left_cancel₀ (pow_ne_zero 4 c₀) (by
      have := h.exists_shift_norm_prod_ge a
      simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, mul_left_comm _ (c ^ _), ← Finset.mul_sum] at this
      simpa only [map_mul, map_pow, map_ofNat, map_prod, map_sum] using this))
  simpa only [map_mul, map_pow, map_ofNat, map_prod, map_sum] using congrArg φ this

theorem phase_is_root_of_unity (h : EvenMatrixThetaRelations 2 E θ) (t : ℚ) :
    ∃ m : ℕ, m ≠ 0 ∧ E t ^ m = 1 := by
  refine ⟨2 * t.den, mul_ne_zero two_ne_zero t.den_nz, ?_⟩
  rw [← zpow_natCast, ← (theta_character_zsmul h _ t).1, ← character_two_mul_1 h t.num,
    ← t.mul_den_eq_num]
  congr 1
  push_cast
  ring

theorem absolute_value_root_of_unity {K : Type} [Field K] (v : AbsoluteValue K ℝ) {w : K}
    (h : ∃ m : ℕ, m ≠ 0 ∧ w ^ m = 1) :
    v w = 1 := by
  obtain ⟨m, z, e⟩ := h
  have := congrArg v e
  rw [map_pow, map_one] at this
  exact (pow_eq_one_iff_of_nonneg (v.nonneg _) z).1 this

theorem exists_theta_residue_representative (h : EvenMatrixThetaRelations 2 E θ) {m : ℕ} (z : m ≠ 0)
    (l : m • a ∈ prime_matrix_lattice n) :
    ∃ (c : paired_residue_indices n m) (t : ℚ), θ a = E t * θ (matrix_parameter_of_residues c) := by
  obtain ⟨c, e⟩ := exists_residue_pair_mod_lattice z l
  exact ⟨c, _, (congrArg θ (add_sub_cancel (matrix_parameter_of_residues c) a).symm).trans (h.eve_101 _ _ e)⟩

theorem theta_fourth_power_expansion_1 (h : QuarticThetaRelations E θ) {m : ℕ} (z : m ≠ 0) (d : 2 ∣ m) :
    ∃ (s : paired_residue_indices n m → paired_residue_indices n 2 → paired_residue_indices n m) (w : paired_residue_indices n m → paired_residue_indices n 2 →
      ℚ), ∀ t,
      2 ^ Fintype.card n * θ (matrix_parameter_of_residues t) ^ 4 = ∑ b,
        E (w t b) * (θ (matrix_parameter_of_residues (s t b)) * θ (matrix_parameter_of_residues b) ^ 3) := by
  choose s w e using fun (x : paired_residue_indices n m) (b : paired_residue_indices n 2) =>
    exists_theta_residue_representative h.affine_map_intertwines z (a := 2 • matrix_parameter_of_residues x + matrix_parameter_of_residues b) (by
      rw [smul_add, smul_comm]
      exact add_mem (nsmul_mem (nsmul_residue_mem_lattice z x) 2)
        (smul_mem_prime_lattice_of_dvd d (nsmul_residue_mem_lattice two_ne_zero b)))
  refine ⟨s, fun t b => matrix_parameter_pairing (matrix_parameter_of_residues b) (2 • matrix_parameter_of_residues t) + w t b,
    fun t => ?_⟩
  have := h.exists_shift_norm_prod_ge ![2 • matrix_parameter_of_residues t, 0, 0, 0]
  have s₁ : ∑ j, (![2 • matrix_parameter_of_residues t, 0, 0, 0] : Fin 4 →
    matrix_parameter_space n) j = 2 • matrix_parameter_of_residues t := by simp [Fin.sum_univ_four]
  have s₂ : (2 : ℚ)⁻¹ • 2 • matrix_parameter_of_residues t = matrix_parameter_of_residues t := by module
  simp only [s₁, s₂, Fin.prod_univ_four, Matrix.cons_val, zero_sub, zero_add, h.affine_map_intertwines.even,
    show 2 • matrix_parameter_of_residues t - matrix_parameter_of_residues t = matrix_parameter_of_residues t by abel, e] at this
  refine Eq.trans (by ring) (this.trans (Finset.sum_congr rfl fun b _ => ?_))
  rw [h.affine_map_intertwines.add]
  ring

theorem exists_quartic_term_bound {K T B : Type} [Field K] [Fintype T] [Fintype B] [Nonempty B]
    {X : T → K} {a : B → K}
    {s : T → B → T} {w : T → B → K} {q : K}
    (h : ∀ t, q * X t ^ 4 = ∑ b, w t b * (X (s t b) * a b ^ 3))
    (v : AbsoluteValue K ℝ) (hw : ∀ t b, v (w t b) = 1) {c : ℝ} (h₂ : v q ≤ c)
    (h₃ : ∀ (f : B → K) (M : ℝ), 0 ≤ M → (∀ σ, v (f σ) ≤ M) → v (∑ σ, f σ) ≤ c * M) (t : T) :
    ∃ b, v (q * X t) ≤ c * v (a b) := by
  have : Nonempty T := ⟨t⟩
  have c0 : 0 ≤ c := (v.nonneg _).trans h₂
  obtain ⟨t₀, hm⟩ := Finite.exists_max fun t => v (X t)
  obtain ⟨b₀, ha⟩ := Finite.exists_max fun b => v (a b)
  refine ⟨b₀, ?_⟩
  have k := h₃ (fun b => w t₀ b * (X (s t₀ b) * a b ^ 3)) (v (X t₀) * v (a b₀) ^ 3) (by positivity)
    fun b => by
      rw [map_mul, hw, one_mul, map_mul, map_pow]
      exact mul_le_mul (hm _) (pow_le_pow_left₀ (v.nonneg _) (ha b) 3) (by positivity) (v.nonneg _)
  rw [← h, map_mul, map_pow] at k
  rw [map_mul]
  refine (mul_le_mul_of_nonneg_left (hm t) (v.nonneg _)).trans ?_
  rcases (v.nonneg (X t₀)).eq_or_lt with z | m1
  · rw [← z, mul_zero]
    positivity
  refine le_of_pow_le_pow_left₀ three_ne_zero (by positivity) (le_of_mul_le_mul_right ?_ m1)
  calc _ = v q ^ 2 * (v q * v (X t₀) ^ 4) := by ring
    _ ≤ c ^ 2 * (c * (v (X t₀) * v (a b₀) ^ 3)) :=
      mul_le_mul (pow_le_pow_left₀ (v.nonneg _) h₂ 2) k (by positivity) (by positivity)
    _ = _ := by ring

theorem quartic_system_absolute_value_bound {K T : Type} [Field K] [Fintype T] {X : T →
    K} {a : paired_residue_indices n 2 → K}
    {s : T → paired_residue_indices n 2 → T} {w : T → paired_residue_indices n 2 → K}
    (h : ∀ t, 2 ^ Fintype.card n * X t ^ 4 = ∑ b, w t b * (X (s t b) * a b ^ 3))
    (v : AbsoluteValue K ℝ) (hw : ∀ t b, v (w t b) = 1) (t : T) :
    (∃ b, v (2 ^ Fintype.card n * X t) ≤ 8 ^ Fintype.card n * v (a b)) ∧
      (IsNonarchimedean v → ∃ b, v (2 ^ Fintype.card n * X t) ≤ v (a b)) := by
  refine ⟨exists_quartic_term_bound h v hw ?_ (fun f M M0 b => ?_) t, fun u => ?_⟩
  · rw [map_pow]
    refine pow_le_pow_left₀ (v.nonneg _) ?_ _
    have := v.add_le 1 1
    rw [one_add_one_eq_two, map_one] at this
    linarith
  · refine (v.sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ M fun t _ => b t).trans ?_)
    rw [nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ M0
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    push_cast
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  · simpa only [one_mul] using exists_quartic_term_bound (c := 1) h v hw (by
      rw [map_pow]
      refine pow_le_one₀ (v.nonneg _) ?_
      have := u 1 1
      rwa [one_add_one_eq_two, map_one, max_self] at this) (fun f M M0 b =>
        u.apply_sum_univ_le.trans (by rw [one_mul]; exact Real.iSup_le b M0)) t

theorem exists_nsmul_mem_lattice (a : matrix_parameter_space n) :
    ∃ N : ℕ, N ≠ 0 ∧ N • a ∈ prime_matrix_lattice n := by
  obtain ⟨N, e⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ)
    (Sum.elim a.1 a.2)
  have is_compatible_lie_extension : (N : ℤ) ≠ 0 := nonZeroDivisors.coe_ne_zero N
  choose z e using e
  have : (N : ℤ) • a ∈ prime_matrix_lattice n :=
    mem_matrix_lattice_iff_2.2 ⟨(fun i => z (.inl i), fun i => z (.inr i)),
    Prod.ext (funext fun i => (e (.inl i)).symm) (funext fun i => (e (.inr i)).symm)⟩
  refine ⟨(N : ℤ).natAbs, Int.natAbs_ne_zero.2 is_compatible_lie_extension, ?_⟩
  rw [← natCast_zsmul]
  rcases Int.natAbs_eq (N : ℤ) with q | q
  · rwa [← q]
  · rwa [← neg_mem_iff, ← neg_zsmul, ← q]

theorem QuarticThetaRelations.exists_maximal_theta_residue (h : QuarticThetaRelations E θ) (v : AbsoluteValue k ℝ)
    (a : matrix_parameter_space n) :
    (∃ b : paired_residue_indices n 2, v (2 ^ Fintype.card n * θ a) ≤ 8 ^ Fintype.card n * v
      (θ (matrix_parameter_of_residues b))) ∧
      (IsNonarchimedean v → ∃ b : paired_residue_indices n 2,
        v (2 ^ Fintype.card n * θ a) ≤ v (θ (matrix_parameter_of_residues b))) := by
  obtain ⟨N, z, l⟩ := exists_nsmul_mem_lattice a
  have z' : 2 * N ≠ 0 := mul_ne_zero two_ne_zero z
  obtain ⟨s, w, e⟩ := theta_fourth_power_expansion_1 h z' (dvd_mul_right 2 N)
  obtain ⟨c, t, u⟩ :=
    exists_theta_residue_representative h.affine_map_intertwines z' (smul_mem_prime_lattice_of_dvd (dvd_mul_left N 2) l)
  have := quartic_system_absolute_value_bound (X := fun t => θ (matrix_parameter_of_residues t)) (a := fun b =>
    θ (matrix_parameter_of_residues b)) e v
    (fun t b => absolute_value_root_of_unity v (phase_is_root_of_unity h.affine_map_intertwines _)) c
  rwa [u, mul_left_comm, map_mul,
    absolute_value_root_of_unity v (phase_is_root_of_unity h.affine_map_intertwines _), one_mul]

theorem exists_lattice_shift_ne_zero (h : QuarticThetaRelations E θ) (t : (2 : k) ≠ 0) (c : Fin 4 →
    matrix_parameter_space n) (z : ∀ i, θ (c i) ≠ 0) (i : Fin 4) :
    ∃ b, 2 • b ∈ prime_matrix_lattice n ∧ θ (c i - (2 : ℚ)⁻¹ • ∑ j, c j + b) ≠ 0 := by
  have := h.exists_shift_norm_prod_ge fun i => c i - (2 : ℚ)⁻¹ • ∑ j, c j
  have e : ∀ i, c i - (2 : ℚ)⁻¹ • ∑ j, c j - (2 : ℚ)⁻¹ • ∑ l, (c l - (2 : ℚ)⁻¹ • ∑ j, c j) = c i :=
    fun i => by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      module
  simp only [e] at this
  have o := mul_ne_zero (pow_ne_zero (Fintype.card n) t) (Finset.prod_ne_zero_iff.2 fun i
    (_ : i ∈ Finset.univ) => z i)
  rw [this] at o
  obtain ⟨b, -, o⟩ := Finset.exists_ne_zero_of_sum_ne_zero o
  exact ⟨matrix_parameter_of_residues b, nsmul_residue_mem_lattice two_ne_zero b,
    Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul o) i (Finset.mem_univ i)⟩

theorem QuarticThetaRelations.theta_bound_of_nonvanishing (h : QuarticThetaRelations E θ) (t : (2 : k) ≠ 0) (d : 8 ∣ r)
    (z : r ≠ 0)
    (s : paired_residue_criterion fun b : paired_residue_indices n r => θ (matrix_parameter_of_residues b) ≠ 0) :
      quartic_theta_relations θ := by
  let P : matrix_parameter_space n → Prop := fun a => ∃ b, 2 • b ∈ prime_matrix_lattice n ∧ θ (a + b) ≠ 0
  have p0 : ∀ {a}, θ a ≠ 0 → P a := fun o => ⟨0, by simp, by rwa [add_zero]⟩
  have exists_subst_hom_preserving_constant : ∀ {c e}, P c → P e → P (e - c) := by
    rintro c e ⟨x, x1, deformed_anticommutator⟩ ⟨y, mixed_anticommutator_eq_scaled_delta, y2⟩
    obtain ⟨b, evr_100, blm_100⟩ :=
      exists_lattice_shift_ne_zero h t ![c + x, c + x, e + y, -(e + y)] (fun i => by
      fin_cases i
      exacts [deformed_anticommutator, deformed_anticommutator, y2, (h.affine_map_intertwines.even _).trans_ne y2]) 2
    refine ⟨y - x + b, ?_, ?_⟩
    · rw [smul_add, smul_sub]
      exact add_mem (sub_mem mixed_anticommutator_eq_scaled_delta x1) evr_100
    · convert blm_100 using 2
      simp only [Fin.sum_univ_four, Matrix.cons_val]
      module
  have s' : ∀ a, 8 • a ∈ prime_matrix_lattice n → ∃ b, 4 • b ∈ prime_matrix_lattice n ∧ θ (a + b) ≠ 0 :=
    fun a l => by
    obtain ⟨c, e⟩ := exists_residue_pair_mod_lattice z (smul_mem_prime_lattice_of_dvd d l)
    obtain ⟨c', c1, c2⟩ := s c
    refine ⟨matrix_parameter_of_residues c' - a, ?_, by rwa [add_sub_cancel]⟩
    convert sub_mem c1 (nsmul_mem e 4) using 1
    module
  obtain ⟨f, f1, f2⟩ : P 0 := by
    obtain ⟨b, -, o⟩ := s' 0 (by simp)
    exact sub_self (0 + b) ▸ exists_subst_hom_preserving_constant (p0 o) (p0 o)
  rw [zero_add] at f2
  have p2 : ∀ {b}, 2 • b ∈ prime_matrix_lattice n → P b := fun {b} l =>
    ⟨f - b, smul_sub 2 f b ▸ sub_mem f1 l, by rwa [add_sub_cancel]⟩
  have transpose_mul_form_eq_form_mul : ∀ {b}, 4 • b ∈ prime_matrix_lattice n → P b := fun {b} l => by
    obtain ⟨x, x1, deformed_anticommutator⟩ := s' ((2 : ℚ)⁻¹ • b) (by convert l using 1; module)
    convert exists_subst_hom_preserving_constant (exists_subst_hom_preserving_constant (p0 deformed_anticommutator) (p2 (b := 2 • x) (by convert x1 using 1; module))) (p0 deformed_anticommutator) using 1
    module
  have hf : ∀ {a}, P (2 • a) → P a := by
    rintro a ⟨x, x1, deformed_anticommutator⟩
    have := exists_lattice_shift_ne_zero h t ![2 • a + x, f, -f, f] (fun i => by
      fin_cases i
      exacts [deformed_anticommutator, f2, (h.affine_map_intertwines.even _).trans_ne f2, f2]) 0
    convert exists_subst_hom_preserving_constant (transpose_mul_form_eq_form_mul (b := (2 : ℚ)⁻¹ • (x - f)) (by
      convert sub_mem x1 f1 using 1; module)) this using 1
    simp only [Fin.sum_univ_four, Matrix.cons_val]
    module
  rintro a ⟨j, l⟩
  induction j generalizing a with
  | zero => exact p2 (nsmul_mem (by simpa using l) 2)
  | succ j ih => exact hf (ih _ (by rwa [← mul_smul, ← pow_succ]))

end ExplicitBounds_1.ArithmeticLinearAlgebra.operator_compatibility

end

end

section
open ExplicitBounds_1.torsion_conjecture
open Module Matrix
noncomputable section
namespace ExplicitBounds_1.ArithmeticLinearAlgebra.operator_compatibility

variable {n : Type} [Fintype n] [DecidableEq n] {g r p q : ℕ} [Fact p.Prime] {L : padic_galois_group}
  {ε : rational_alg_closure →+* PadicAlgCl p} {E : ℚ → rational_alg_closure} {θ θ' : matrix_parameter_space n → rational_alg_closure}
  {τ : number_field_extension_data_1 L}

theorem theta_eq_phase_mul_residue_value {m : ℕ} (z : r ≠ 0) (d : m ∣ r) {a : matrix_parameter_space n}
    (h : m • a ∈ prime_matrix_lattice n) :
    ∃ (b : paired_residue_indices n r) (s : ℚ), ∀ {k : Type} [Field k] {E : ℚ → k} {θ : matrix_parameter_space n → k},
      QuarticThetaRelations E θ →
      θ a = E s * θ (matrix_parameter_of_residues b) := by
  obtain ⟨c, rfl⟩ := d
  obtain ⟨w, e⟩ :=
    mem_matrix_lattice_iff_2.1 (show (m * c) • a ∈ prime_matrix_lattice n by
      rw [mul_comm, mul_smul]; exact nsmul_mem h c)
  obtain ⟨b, l, -⟩ := exists_lattice_residue_representative z e
  exact ⟨b, _, fun k =>
    (congrArg _ (add_sub_cancel _ _).symm).trans (k.affine_map_intertwines.eve_101 (matrix_parameter_of_residues b) _ l)⟩

theorem theta_phase_norm_eq_one (h : QuarticThetaRelations E θ) (s : ℚ) : ‖ε (E s)‖ = 1 := by
  have k : ∀ N : ℕ, E s ^ N = E (N * s) := fun N => by
    induction N with
    | zero => simp [character_zero_1 h.affine_map_intertwines]
    | succ N ih => rw [pow_succ, ih, ← h.affine_map_intertwines.add]; congr 1; push_cast; ring
  have := k (2 * s.den)
  rw [show ((2 * s.den : ℕ) : ℚ) * s = 2 * s.num by push_cast; rw [mul_assoc, Rat.den_mul_eq_num],
    character_two_mul_1 h.affine_map_intertwines] at this
  refine (pow_eq_one_iff_of_nonneg (norm_nonneg _) (mul_ne_zero two_ne_zero s.den_nz)).1 ?_
  rw [← norm_pow, ← map_pow, this, map_one, norm_one]

section
variable {R : Subring rational_alg_closure} {F : Type} [Field F] [CharP F p] {ρ : R →+* F} (hR : ∀ x, x ∈ R ↔
    ‖ε x‖ ≤ 1)
  (hρ : ∀ x : R, ρ x = 0 ↔ ‖ε x‖ < 1) (t : p ≠ 2)
include t

theorem two_ne_zero_3 : (2 : F) ≠ 0 :=
  fun e => t ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1
  ((CharP.cast_eq_zero_iff F p 2).1 (by exact_mod_cast e)))

include hR hρ

theorem exists_integral_theta_normalization (h : QuarticThetaRelations E θ) (d : 8 ∣ r) (z : r ≠ 0) {m : rational_alg_closure}
    (m0 : m ≠ 0)
    (b : ∀ b : paired_residue_indices n r, ‖ε (θ (matrix_parameter_of_residues b) / m)‖ ≤ 1) :
      ∃ ϑ : matrix_parameter_space n → R, ∀ a, θ a = m * ϑ a := by
  have two : ‖ε 2‖ = 1 := le_antisymm ((hR 2).1 (ofNat_mem R 2)) (not_lt.1 fun l =>
    two_ne_zero_3 (F := F) t ((map_ofNat ρ 2).symm.trans ((hρ 2).2 l)))
  refine ⟨fun a => ⟨θ a / m, (hR _).2 ?_⟩, fun a => (mul_div_cancel₀ _ m0).symm⟩
  obtain ⟨c, e⟩ :=
    (h.exists_maximal_theta_residue ((NormedField.toAbsoluteValue _).comp ε.injective) a).2 fun x y => by
    change ‖ε (x + y)‖ ≤ max ‖ε x‖ ‖ε y‖
    rw [map_add]
    exact IsUltrametricDist.norm_add_le_max _ _
  change ‖ε _‖ ≤ ‖ε _‖ at e
  obtain ⟨c', s, k⟩ :=
    theta_eq_phase_mul_residue_value z ((by
      norm_num : 2 ∣ 8).trans d) (nsmul_residue_mem_lattice two_ne_zero c)
  rw [k h, map_mul, map_mul, norm_mul, norm_mul, map_pow, norm_pow, two, one_pow,
    theta_phase_norm_eq_one h, one_mul,
    one_mul] at e
  refine le_trans ?_ (b c')
  rw [map_div₀, map_div₀, norm_div, norm_div]
  gcongr

omit t in
theorem exists_frobenius_lift_value (f : is_frobenius_lift_1 ε q τ.1) (y : R) :
    ∃ y' : R, τ.1 y = y' ∧ ρ y' = ρ y ^ q := by
  have l := f y ((hR _).1 y.2)
  have m₁ := (hR _).2 l.le
  obtain ⟨w, e⟩ : ∃ w : R, (w : rational_alg_closure) = τ.1 y - y ^ q := ⟨⟨_, m₁⟩, rfl⟩
  rw [← e] at l
  refine ⟨w + y ^ q, ?_, ?_⟩
  · rw [AddMemClass.coe_add, e, SubmonoidClass.coe_pow, sub_add_cancel]
  · rw [map_add, (hρ w).2 l, zero_add, map_pow]

omit t in
theorem residue_powers_proportional {ι : Type} (h_arg_8688 : q ≠ 0) (f : is_frobenius_lift_1 ε q τ.1)
    {x x' : ι →
    R} {κ : rational_alg_closure}
    (h : ∀ b, τ.1 (x b) = κ * x' b) (o : ∃ b, ρ (x b) ≠ 0) (o' : ∃ b, ρ (x' b) ≠ 0) :
    ∃ c, c ≠ 0 ∧ ∀ b, ρ (x b) ^ q = c * ρ (x' b) := by
  have h_mem_1338 : κ ∈ R := by
    obtain ⟨b, o⟩ := o'
    obtain ⟨y, e₁, -⟩ := exists_frobenius_lift_value hR hρ f (x b)
    have := (hR _).1 y.2
    rw [← e₁, h, map_mul, norm_mul] at this
    exact (hR _).2 ((le_mul_of_one_le_right (norm_nonneg _) (not_lt.1 (mt (hρ _).2 o))).trans this)
  have key : ∀ b, ρ (x b) ^ q = ρ ⟨κ, h_mem_1338⟩ * ρ (x' b) := fun b => by
    obtain ⟨y, e₁, e₂⟩ := exists_frobenius_lift_value hR hρ f (x b)
    rw [← e₂, ← map_mul]
    exact congrArg ρ (Subtype.ext (e₁.symm.trans (h b)))
  obtain ⟨b, o⟩ := o
  exact ⟨ρ ⟨κ, h_mem_1338⟩, left_ne_zero_of_mul ((key b).symm.trans_ne (pow_ne_zero q o)), key⟩

theorem reduced_theta_nonvanishing (h : QuarticThetaRelations E θ) (d : 8 ∣ r) (z : r ≠ 0)
    (u : padic_residue_pair_condition ε fun b : paired_residue_indices n r => θ (matrix_parameter_of_residues b)) :
    ∃ (m : rational_alg_closure) (ϑ : matrix_parameter_space n → R), m ≠ 0 ∧ (∀ a, θ a = m * ϑ a) ∧
      paired_residue_criterion fun b : paired_residue_indices n r => ρ (ϑ (matrix_parameter_of_residues b)) ≠ 0 := by
  have := NeZero.mk z
  obtain ⟨b₀, -, m0, homogeneous_relation_matrix⟩ := u default
  have p0 := norm_pos_iff.2 ((_root_.map_ne_zero ε).2 m0)
  obtain ⟨ϑ, e⟩ := exists_integral_theta_normalization hR hρ t h d z m0 fun b => by
    rw [map_div₀, norm_div, div_le_one p0]
    exact homogeneous_relation_matrix b
  refine ⟨_, ϑ, m0, e, fun b => (u b).imp fun b' k => ⟨k.1, mt (hρ _).1 (not_lt.2 ?_)⟩⟩
  have := k.2.2 b₀
  beta_reduce at this
  rwa [e (matrix_parameter_of_residues b'), map_mul, norm_mul, le_mul_iff_one_le_right p0] at this

end

theorem quartic_theta_relations_of_rescaling {R : Subring rational_alg_closure} {F : Type} [Field F] (ρ : R →+* F)
    (h : QuarticThetaRelations E θ) {e : ℚ → R} {ϑ : matrix_parameter_space n → R}
    {m : rational_alg_closure} (m0 : m ≠ 0) (he : ∀ s, E s = e s) (hθ : ∀ a, θ a = m * ϑ a) :
    QuarticThetaRelations (fun s => ρ (e s)) fun a => ρ (ϑ a) :=
  QuarticThetaRelations.map (f := R.subtype) R.subtype_injective ρ m0 (by
    rwa [funext he, funext hθ] at h)

end ExplicitBounds_1.ArithmeticLinearAlgebra.operator_compatibility

end

end

section
open ExplicitBounds_1.torsion_conjecture
open Matrix Module

noncomputable section
namespace ExplicitBounds_1.ArithmeticLinearAlgebra.operator_compatibility

variable {e : rational_alg_closure →+* ℂ} {ε : ℚ → rational_alg_closure}

theorem frobenius_lift_pow {L : padic_galois_group} {p q : ℕ} [Fact p.Prime]
    {ι : rational_alg_closure →+* PadicAlgCl p} {γ : number_field_extension_data_1 L} (f : is_frobenius_lift_1 ι q γ.1)
    (r : ℕ) : is_frobenius_lift_1 ι (q ^ r) (γ ^ r).1 := fun z m => by
  obtain ⟨R, F, _, _, _, ρ, -, hR, hρ, -⟩ := exists_residue_representation ι
  obtain ⟨x, rfl⟩ : ∃ x : R, x = z := ⟨⟨z, (hR _).2 m⟩, rfl⟩
  obtain ⟨y', a, b⟩ : ∃ y' : R, (γ ^ r).1 x = y' ∧ ρ y' = ρ x ^ q ^ r := by
    induction r with
    | zero => exact ⟨x, by simp, by simp⟩
    | succ r k =>
      obtain ⟨y, a, b⟩ := k
      obtain ⟨y', a', b'⟩ := exists_frobenius_lift_value hR hρ f y
      exact ⟨y', by rw [pow_succ', Subgroup.coe_mul, RingAut.mul_apply, a, a'],
        by rw [b', b, ← pow_mul, pow_succ]⟩
  have := (hρ (y' - x ^ q ^ r)).1 (by rw [map_sub, map_pow, b, sub_self])
  rwa [AddSubgroupClass.coe_sub, SubmonoidClass.coe_pow, ← a] at this

end ExplicitBounds_1.ArithmeticLinearAlgebra.operator_compatibility

end

end

section
open Matrix Polynomial
noncomputable section
namespace ExplicitBounds_1.ArithmeticLinearAlgebra.operator_compatibility

variable {n : Type} [Fintype n] [DecidableEq n] {k : Type}

theorem exists_unit_theta_translate [NormedField k] [IsUltrametricDist k] {E : ℚ →
    k} {θ : matrix_parameter_space n → k} (h : QuarticThetaRelations E θ) (t : ‖(2 : k)‖ = 1)
    (u : ∀ s, ‖E s‖ = 1) (le : ∀ a, ‖θ a‖ ≤ 1) (s : ∀ a, matrix_parameter_condition a → ∃ b,
      2 • b ∈ prime_matrix_lattice n ∧ ‖θ (a + b)‖ = 1)
    (ne : ∀ a, ∃ b : paired_residue_indices n 4, θ (a + matrix_parameter_of_residues b) ≠ 0) (a : matrix_parameter_space n) :
      ∃ b : paired_residue_indices n 4, ‖θ (a + matrix_parameter_of_residues b)‖ = 1 := by
  choose ν hν using fun A => Finite.exists_max fun i : paired_residue_indices n 4 =>
    ‖θ (A + matrix_parameter_of_residues i)‖
  have homogeneous_relation_matrix (A β) (m : 4 • β ∈ prime_matrix_lattice n) :
    ‖θ (A + β)‖ ≤ ‖θ (A + matrix_parameter_of_residues (ν A))‖ := by
    obtain ⟨i, w, e⟩ := theta_translate_eq_phase_mul E m
    simpa [matrix_parameter_pairing_1, u] using (congrArg norm (e θ h.affine_map_intertwines A)).trans_le (by
      simpa [matrix_parameter_pairing_1, u] using hν A i)
  have m := fun i : paired_residue_indices n 4 => nsmul_residue_mem_lattice four_ne_zero i
  have up {A A'} (l : A - A' ∈ prime_matrix_lattice n) :
    ‖θ (A + matrix_parameter_of_residues (ν A))‖ ≤ ‖θ (A' + matrix_parameter_of_residues (ν A'))‖ := by
    convert homogeneous_relation_matrix A' (A - A' + matrix_parameter_of_residues (ν A)) (smul_add 4 (A - A') _ ▸ add_mem
      (nsmul_mem l 4) (m _)) using 3
    abel
  obtain ⟨N, z, o⟩ := exists_nsmul_mem_lattice a
  have := NeZero.mk z
  obtain ⟨c, hc⟩ :=
    Finite.exists_min fun c : paired_residue_indices n N =>
    ‖θ (matrix_parameter_of_residues c + matrix_parameter_of_residues (ν (matrix_parameter_of_residues c)))‖
  have lo (A) (o : N • A ∈ prime_matrix_lattice n) :
    ‖θ (matrix_parameter_of_residues c + matrix_parameter_of_residues (ν (matrix_parameter_of_residues c)))‖ ≤ ‖θ
    (A + matrix_parameter_of_residues (ν A))‖ :=
    (exists_residue_pair_mod_lattice z o).elim fun b l => (hc b).trans (up (neg_sub A _ ▸ neg_mem l))
  refine ⟨ν a, (le _).antisymm (le_trans ?_ (lo a o))⟩
  have l := lo (2 • matrix_parameter_of_residues c) (smul_comm N 2 (matrix_parameter_of_residues c) ▸ nsmul_mem
    (nsmul_residue_mem_lattice z c) 2)
  generalize matrix_parameter_of_residues c = B at l ⊢
  obtain ⟨x, x₁, x₂⟩ := s 0 ⟨0, by simp⟩
  obtain ⟨y, y₁, y₂⟩ := s (-matrix_parameter_of_residues (ν (2 • B))) (matrix_parameter_condition.exi_106 ⟨2, m _⟩)
  have m₁ := m (ν (2 • B))
  generalize matrix_parameter_of_residues (ν (2 • B)) = β at l y₂ m₁
  obtain ⟨δ, rfl⟩ : ∃ δ, y = 2 • δ := ⟨(2 : ℚ)⁻¹ • y, by module⟩
  replace y₁ : 4 • δ ∈ prime_matrix_lattice n := by rwa [smul_smul] at y₁
  have e := congrArg norm (h.exists_shift_norm_prod_ge ![B + (β - δ - x), -(B + (β - δ + x)), -(B + δ), -(B + δ)])
  rw [show ∑ j, ![B + (β - δ - x), -(B + (β - δ + x)), -(B + δ),
    -(B + δ)] j = (2 : ℚ) • -(B + δ + x) by
    simp only [Fin.sum_univ_four, cons_val]; module, inv_smul_smul₀ two_ne_zero] at e
  simp only [Fin.prod_univ_four, cons_val, norm_mul, norm_pow, t,
    show B + (β - δ - x) - -(B + δ + x) = 2 • B + β by module,
    show -(B + (β - δ + x)) - -(B + δ + x) = -β + 2 • δ by
      module, show -(B + δ) - -(B + δ + x) = 0 + x by module,
    x₂, y₂, one_pow, mul_one, one_mul] at e
  have p : 0 < ‖θ (B + matrix_parameter_of_residues (ν B))‖ :=
    (ne B).elim fun b o => (norm_pos_iff.2 o).trans_le (hν B b)
  have : ‖θ (2 • B + β)‖ ≤ ‖θ (B + matrix_parameter_of_residues (ν B))‖ ^ 4 := e.trans_le
    (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun b _ => by
      have b₁ := four_smul_mem_of_two_smul (nsmul_residue_mem_lattice two_ne_zero b)
      have x₃ := four_smul_mem_of_two_smul x₁
      have polynomial_family_relation_of_det_bound (γ) (o : 4 • γ ∈ prime_matrix_lattice n) :
        ‖θ (-(B + γ) + matrix_parameter_of_residues b)‖ ≤ ‖θ (B + matrix_parameter_of_residues (ν B))‖ := by
        rw [← h.affine_map_intertwines.even, show -(-(B + γ) + matrix_parameter_of_residues b) = B + (γ - matrix_parameter_of_residues b) by
          abel]
        exact homogeneous_relation_matrix _ _ (smul_sub 4 γ _ ▸ sub_mem o b₁)
      have a₁ := homogeneous_relation_matrix B (β - δ - x + matrix_parameter_of_residues b) (by
        simpa only [smul_add, smul_sub] using add_mem (sub_mem (sub_mem m₁ y₁) x₃) b₁)
      have a₂ := polynomial_family_relation_of_det_bound (β - δ + x) (by
        simpa only [smul_add, smul_sub] using add_mem (sub_mem m₁ y₁) x₃)
      have a₃ := polynomial_family_relation_of_det_bound δ y₁
      simp only [norm_mul, u, one_mul, add_assoc B, pow_succ, pow_zero]
      gcongr)
  by_contra! o
  exact (l.trans this).not_gt (pow_lt_self_of_lt_one₀ p o (by decide))

theorem theta_regularity_of_nonvanishing_translates [Field k] {E : ℚ → k} {θ : matrix_parameter_space n → k} (h : QuarticThetaRelations E θ)
    (t : (2 : k) ≠ 0) (s : quartic_theta_relations θ)
    (ne : ∀ a, ∃ b : paired_residue_indices n 4, θ (a + matrix_parameter_of_residues b) ≠ 0) : matrix_parameter_function_condition 2 θ :=
      fun a => by
  obtain ⟨i, o⟩ := ne (-a)
  obtain ⟨x, x₁, x₂⟩ := s (matrix_parameter_of_residues i) ⟨2, nsmul_residue_mem_lattice four_ne_zero i⟩
  obtain ⟨b, b₁, b₂⟩ :=
    exists_lattice_shift_ne_zero h t ![-a + matrix_parameter_of_residues i, -a + matrix_parameter_of_residues i,
    matrix_parameter_of_residues i + x, -(matrix_parameter_of_residues i + x)] (fun j => by
    fin_cases j
    exacts [o, o, x₂, (h.affine_map_intertwines.even _).trans_ne x₂]) 2
  refine ⟨x + b, smul_add 2 x b ▸ add_mem x₁ b₁, ?_⟩
  convert b₂ using 2
  simp only [Fin.sum_univ_four, cons_val]
  module

end ExplicitBounds_1.ArithmeticLinearAlgebra.operator_compatibility

end

end
