import P.WeightedMatrixConditionDirectSum_M50401

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.ExactFibreBounds
open Ari_102 Ari_102.number_field_zeta_condition MetricCone Ari_102.Pri_101 w_arith.AllDegreesForm_1
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform weighted_polynomial_submodule_of_lattice_pairs fib_100 lie_preservation_equations prime_measure_space_2 CommonMeasureFamily Core)

namespace last_coordinate_identity
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem constant_coeff_of_valuation_lt_one {i : ℕ} (hi : i ≠ 0) {x y : witt_vector_ring p} (h : (p : witt_vector_ring p) ^ i ∣ x - y) :
    x.coeff 0 = y.coeff 0 := by
  obtain ⟨c, hc⟩ := h
  have e := congrArg WittVector.constantCoeff hc
  rw [map_sub, map_mul, map_pow, map_natCast, CharP.cast_eq_zero, zero_pow hi, zero_mul,
      sub_eq_zero] at e
  exact e

theorem int_cast_is_unit {z : ℤ} (hz : ((z : witt_vector_ring p)).coeff 0 ≠ 0) (N : ℕ) :
    IsUnit (z : ZMod (p ^ (N + 1))) := by
  have hz' : (z : padic_matrix_set_transform p) ≠ 0 := by
    have e : ((z : witt_vector_ring p)).coeff 0 = (z : padic_matrix_set_transform p) :=
        map_intCast (WittVector.constantCoeff (p := p) (R := padic_matrix_set_transform p)) z
    rwa [e] at hz
  rw [PrimeLocalAnalysis.is_unit_iff_reduction_ne_zero, PrimeLocalAnalysis.admissible_ray_of_local_bounds, pow_zero, Nat.div_one, ZMod.natCast_val,
    ZMod.cast_intCast (dvd_pow_self p N.succ_ne_zero)]
  intro h0
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
  exact hz' ((CharP.intCast_eq_zero_iff (padic_matrix_set_transform p) p z).2 h0)

theorem siegel_uniformization_linear_combination {A : Type} [Fintype A] [DecidableEq A] {Z : A → characteristic_locus → ZMod (p ^ n)}
    (int_109 : siegel_uniformization_1 fun ω α => Z α ω) (L : A → ℤ) {a : A} (ha : IsUnit (L a : ZMod (p ^ n))) :
    siegel_uniformization_1 fun ω (_ : Unit) => ∑ β, (L β : ZMod (p ^ n)) * Z β ω := by
  let f : (A → ZMod (p ^ n)) →+ (Unit → ZMod (p ^ n)) :=
    { toFun := fun z _ => ∑ β, (L β : ZMod (p ^ n)) * z β
      map_zero' := by funext; simp
      map_add' := fun x y => by funext; simp [mul_add, Finset.sum_add_distrib] }
  have hf : Function.Surjective f := fun y => ⟨Pi.single a (↑ha.unit⁻¹ * y ()), by
    funext u
    simp only [f, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [Finset.sum_eq_single a (fun b _ hb => by simp [hb]) (by simp), Pi.single_eq_same,
        ← mul_assoc,
      ha.mul_val_inv, one_mul]⟩
  exact int_109.comp (PrimeLocalAnalysis.prime_condition_of_surjective f hf)

theorem lifted_field_basis_one : IntegralDifferentialBasis (1 : Matrix Unit Unit (witt_vector_ring p)) := by
  refine linearIndependent_unique_iff.2 fun h => ?_
  have := congrFun h ()
  simp at this

theorem lifted_basis_of_single_row_1 {A : Type} [DecidableEq A] {a b : A} (hab : a ≠ b) (r : A → witt_vector_ring p)
    (hr : (r a).coeff 0 ≠ 0) :
    IntegralDifferentialBasis (Matrix.of ![r, Pi.single b 1]) := by
  have e : (fun α l => ((Matrix.of ![r, Pi.single b 1] : Matrix (Fin 2) A (witt_vector_ring p)) α l).coeff 0) =
      ![fun l => (r l).coeff 0, fun l => ((Pi.single b 1 : A → witt_vector_ring p) l).coeff 0] := by
    funext α l
    fin_cases α <;> rfl
  unfold IntegralDifferentialBasis
  rw [e, LinearIndependent.pair_iff]
  intro s t h
  have ha := congrFun h a
  have hs : s = 0 := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Pi.single_apply, hab,
        ite_false,
      WittVector.zero_coeff, mul_zero, add_zero] at ha
    exact (mul_eq_zero.1 ha).resolve_right hr
  subst hs
  have hb := congrFun h b
  simpa using hb

section Rule
variable [NeZero p] {W : prime_measure_space_2 p} {ζ : IndependentSum W n} {ξ : local_measure_index W n} {κ : ℝ}

theorem unit_label_weight_identity (F : SumPullbackCompatibility ζ ξ κ) {A : Type} [Fintype A] [DecidableEq A]
    {Z : A → characteristic_locus → ZMod (p ^ n)}
    (int_109 : siegel_uniformization_1 fun ω α => Z α ω) (L : A → ℤ) {a : A} (ha : IsUnit (L a : ZMod (p ^ n)))
    (d : Unit × Fin n → ℝ≥0) :
    ξ Z (Matrix.of fun _ β => (L β : witt_vector_ring p)) d =
        ζ (fun _ : Unit => fun ω => ∑ β, (L β : ZMod (p ^ n)) * Z β ω) d := by
  have h := F.pull Z (Matrix.of fun _ β => L β) 1 d int_109 (siegel_uniformization_linear_combination int_109 L ha) lifted_field_basis_one
  simp only [Matrix.of_apply, Matrix.one_mul] at h
  rw [F.base _ d (siegel_uniformization_linear_combination int_109 L ha)] at h
  rw [h]
  rfl

theorem lifted_basis_coordinate (F : SumPullbackCompatibility ζ ξ κ) {A : Type} [Fintype A] [DecidableEq A]
    {Z : A → characteristic_locus → ZMod (p ^ n)}
    (int_109 : siegel_uniformization_1 fun ω α => Z α ω) (r s : A → witt_vector_ring p) (hw : IntegralDifferentialBasis (Matrix.of ![r, s])) (j : Fin n) :
    ξ Z (Matrix.of ![r, s]) (Pi.single (0, j) 1) =
        ξ Z (Matrix.of fun _ : Unit => r) (Pi.single ((), j) 1) := by
  let i : Unit ↪ Fin 2 := ⟨fun _ => 0, fun _ _ _ => rfl⟩
  have hz : ∀ q : Fin 2 × Fin n, q.1 ∉ Set.range i →
      (Pi.single (0, j) 1 : Fin 2 × Fin n → ℝ≥0) q = 0 :=
    fun q hq => Pi.single_eq_of_ne (fun e => hq ⟨(), by rw [e]; rfl⟩) _
  rw [F.sub Z _ i _ int_109 hw hz]
  congr 1
  funext q
  rcases q with ⟨⟨⟩, k⟩
  by_cases e : k = j
  · subst e
    simp only [i, Pi.single_eq_same]
    exact Pi.single_eq_same (M := fun _ : Fin 2 × Fin n => ℝ≥0) ((0 : Fin 2), k) 1
  · simp [e, i]

theorem witt_two_point_unit_coefficient_estimate (F : SumPullbackCompatibility ζ ξ κ) {A : Type} [Fintype A] [DecidableEq A]
    {Z : A → characteristic_locus → ZMod (p ^ n)}
    (int_109 : siegel_uniformization_1 fun ω α => Z α ω) {a b : A} (hab : a ≠ b) (r : A → witt_vector_ring p) (hr : (r a).coeff 0 ≠ 0)
    (x : witt_vector_ring p)
    {i : ℕ} (j : Fin n) (hj : (j : ℕ) < i) :
    ξ Z (Matrix.of fun _ : Unit => r + ((p : witt_vector_ring p) ^ i * x) • Pi.single b 1)
        (Pi.single ((), j) 1) =
      ξ Z (Matrix.of fun _ : Unit => r) (Pi.single ((), j) 1) := by
  have hr' : ((r + ((p : witt_vector_ring p) ^ i * x) • Pi.single b 1 : A → witt_vector_ring p) a).coeff 0 ≠ 0 := by
    simpa [Pi.single_apply, hab] using hr
  have h_loc_9611 : ∀ k, norm_kronecker_eq_mul (fun j' => (Pi.single (0, j) 1 : Fin 2 × Fin n → ℝ≥0) (0, j')) (k + i) ≤
      norm_kronecker_eq_mul (fun j' => (Pi.single (0, j) 1 : Fin 2 × Fin n → ℝ≥0) (1, j')) k := by
    intro k
    unfold norm_kronecker_eq_mul
    rw [Finset.sum_eq_zero fun j' _ => ?_]
    · exact bot_le
    · by_cases e : j' = j
      · subst e
        exact ite_eq_right_iff.2 fun h => absurd h (by omega)
      · simp [e]
  have sh := F.finite_polynomial_system_estimate Z (Matrix.of ![r, Pi.single b 1]) _ 0 1 i x (by decide) int_109
      (lifted_basis_of_single_row_1 hab r hr) h_loc_9611
  have row : (Matrix.of ![r, Pi.single b 1]).updateRow 0
      ((Matrix.of ![r, Pi.single b 1]) 0 + ((p : witt_vector_ring p) ^ i * x) •
          (Matrix.of ![r, Pi.single b 1]) 1) =
      Matrix.of ![r + ((p : witt_vector_ring p) ^ i * x) • Pi.single b 1, Pi.single b 1] := by
    ext α l
    fin_cases α <;> simp
  rw [row] at sh
  rw [← lifted_basis_coordinate F int_109 _ _ (lifted_basis_of_single_row_1 hab r hr), ← sh,
      lifted_basis_coordinate F int_109 _ _ (lifted_basis_of_single_row_1 hab _ hr')]

theorem witt_weighted_unit_coefficient_estimate (F : SumPullbackCompatibility ζ ξ κ) {A : Type} [Fintype A] [DecidableEq A]
    {Z : A → characteristic_locus → ZMod (p ^ n)}
    (int_109 : siegel_uniformization_1 fun ω α => Z α ω) (w : A → witt_vector_ring p) (r : A → ℤ) {k₀ : A}
    (hk₀ : (w k₀).coeff 0 ≠ 0) {i : ℕ}
    (hi : i ≠ 0) (hwr : ∀ k, (p : witt_vector_ring p) ^ i ∣ w k - r k) (j : Fin n) (hj : (j : ℕ) < i) :
    ξ Z (Matrix.of fun _ : Unit => w) (Pi.single ((), j) 1) =
      ξ Z (Matrix.of fun _ β => (r β : witt_vector_ring p)) (Pi.single ((), j) 1) := by
  have hc : IsUnit (w k₀) := WittVector.isUnit_of_coeff_zero_ne_zero _ hk₀
  have hrc : ((r k₀ : witt_vector_ring p)).coeff 0 = (w k₀).coeff 0 := (constant_coeff_of_valuation_lt_one hi (hwr k₀)).symm
  obtain ⟨v, wed_100⟩ : ∃ v : witt_vector_ring p, w k₀ * v = 1 := ⟨_, hc.mul_val_inv⟩
  obtain ⟨u, h_arg_6372⟩ : ∃ u : witt_vector_ring p, u = (r k₀ : witt_vector_ring p) * v := ⟨_, rfl⟩
  have huc : u * w k₀ = r k₀ := by rw [h_arg_6372, mul_assoc, mul_comm v, wed_100, mul_one]
  have hu : IsUnit u := by
    refine WittVector.isUnit_of_coeff_zero_ne_zero u fun h0 => hk₀ ?_
    have e := congrArg WittVector.constantCoeff huc
    rw [map_mul] at e
    change u.coeff 0 * (w k₀).coeff 0 = ((r k₀ : witt_vector_ring p)).coeff 0 at e
    rw [h0, zero_mul, hrc] at e
    exact e.symm
  have hw : IntegralDifferentialBasis (Matrix.of fun _ : Unit => w) :=
    linearIndependent_unique_iff.2 fun h => hk₀ (by simpa using congrFun h k₀)
  have scale : ξ Z (Matrix.of fun _ : Unit => fun k => u * w k) (Pi.single ((), j) 1) =
      ξ Z (Matrix.of fun _ : Unit => w) (Pi.single ((), j) 1) :=
    F.unit Z (Matrix.of fun _ : Unit => w) (Pi.single ((), j) 1) (fun _ => u) int_109 hw fun _ => hu
  rw [← scale]
  have hd : ∀ k, (p : witt_vector_ring p) ^ i ∣ (r k : witt_vector_ring p) - u * w k := by
    intro k
    have e : (r k : witt_vector_ring p) - u * w k = -(w k - r k) + (w k₀ - r k₀) * v * w k := by
      linear_combination (-(w k)) * h_arg_6372 + (-(w k)) * wed_100
    rw [e]
    exact (hwr k).neg_right.add (((hwr k₀).mul_right _).mul_right _)
  choose y hy using hd
  obtain ⟨x, hx⟩ : ∃ x : A → witt_vector_ring p, x = fun k => if k = k₀ then 0 else y k := ⟨_, rfl⟩
  have hx₀ : x k₀ = 0 := by simp [hx]
  have h_ne_zero_1136 : (u * w k₀).coeff 0 ≠ 0 := by
    rw [huc, hrc]
    exact hk₀
  have step : ∀ T : Finset A, ξ Z (Matrix.of fun _ : Unit =>
      (fun k => u * w k) + ∑ b ∈ T, ((p : witt_vector_ring p) ^ i * x b) • Pi.single b 1)
          (Pi.single ((), j) 1) =
      ξ Z (Matrix.of fun _ : Unit => fun k => u * w k) (Pi.single ((), j) 1) := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp
    | insert b T h_loc_2699 ih =>
      rw [Finset.sum_insert h_loc_2699, add_left_comm, add_comm (((p : witt_vector_ring p) ^ i * x b) • Pi.single b 1)]
      by_cases hb : b = k₀
      · subst hb
        rw [hx₀, mul_zero, zero_smul, add_zero, ih]
      · have zero : (∑ b' ∈ T, ((p : witt_vector_ring p) ^ i * x b') • (Pi.single b' 1 : A → witt_vector_ring p))
            k₀ = 0 := by
          rw [Finset.sum_apply]
          refine Finset.sum_eq_zero fun b' _ => ?_
          by_cases e : b' = k₀
          · subst e
            simp [hx₀]
          · simp [Ne.symm e]
        rw [witt_two_point_unit_coefficient_estimate F int_109 (Ne.symm hb) _
            (by rw [Pi.add_apply, zero, add_zero]; exact h_ne_zero_1136) _ j hj, ih]
  rw [← step Finset.univ]
  congr 2
  funext _ k
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite,
      mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  by_cases hk : k = k₀
  · subst hk
    rw [hx₀, mul_zero, add_zero]
    exact huc
  · rw [show x k = y k by simp [hx, hk], ← hy k]
    ring

end Rule

theorem reduce_sum_zmod_mul {A : Type} [Fintype A] {j N : ℕ} (h : j ≤ N) (L : A → ℤ) (Z : A → ZMod (p ^ N)) :
    PrimeLocalAnalysis.dist_le_of_rare_residue_error p j (∑ β, (L β : ZMod (p ^ N)) * Z β) = ∑ β,
        (L β : ZMod (p ^ j)) * PrimeLocalAnalysis.dist_le_of_rare_residue_error p j (Z β) := by
  simp only [PrimeLocalAnalysis.prime_power_reduction_eq_cast_hom h, map_sum, map_mul, map_intCast]

section Dense
variable [NeZero p] {W : prime_measure_space_2 p} {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D) (U : Set ℝ) [W.IsDense]

theorem rare_residue_error_bound (hγ : InseparableResidueComparison p (recursive_weight_bound U)) {m o : ℕ} (ho : o < m + 1) {L : characteristic_locus → ZMod (p ^ (m + 1))}
    (hL : siegel_uniformization_1 fun ω (_ : Unit) => L ω) :
    S.exists_simultaneous_valuation_witness (recursive_weight_bound U) (o + 1) (fun _ : Unit => fun ω => PrimeLocalAnalysis.dist_le_of_rare_residue_error p (o + 1) (L ω))
        (Pi.single ((), Fin.last o) 1) =
      S.exists_simultaneous_valuation_witness (recursive_weight_bound U) (m + 1) (fun _ : Unit => L) (Pi.single ((), ⟨o, ho⟩) 1) := by
  have hL' : siegel_uniformization_1 fun ω (_ : Unit) => PrimeLocalAnalysis.dist_le_of_rare_residue_error p (o + 1) (L ω) :=
    uniformization_reduce_pow hL (k := fun _ => o + 1) fun _ => by omega
  rw [S.eval_single_eq_coordinate hγ hL', S.eval_single_eq_coordinate hγ hL, Fin.val_last]
  rw [← S.filtration_up_trans (n := m + 1) (j := o + 1) (j' := o + 1) le_rfl (by omega)]
  rfl

end Dense
end last_coordinate_identity

open last_coordinate_identity in
theorem last_coordinate_identity_holds : last_coordinate_identity := by
  intro p _ _ W _ D S U lam m _ _ ok o ho ξ coordinate_values hξ h_loc_11991 A _ _ Z w int_109 hw hr
  choose r hr using hr
  obtain ⟨k₀, hk₀⟩ : ∃ k, (w () k).coeff 0 ≠ 0 := by
    by_contra h
    push Not at h
    exact (linearIndependent_unique_iff.1 hw) (funext fun k => h k)
  have hrk : ((r k₀ : witt_vector_ring p)).coeff 0 ≠ 0 := by
    rwa [← constant_coeff_of_valuation_lt_one (Nat.succ_ne_zero o) (hr k₀)]
  have hZ' : siegel_uniformization_1 fun ω α => PrimeLocalAnalysis.dist_le_of_rare_residue_error p (o + 1) (Z α ω) :=
    uniformization_reduce_pow int_109 (k := fun _ => o + 1) fun _ => by omega
  have low := h_loc_11991.1.1.congr (fun α ω => PrimeLocalAnalysis.dist_le_of_rare_residue_error p (o + 1) (Z α ω)) w
      (Matrix.of fun _ β => (r β : witt_vector_ring p))
    (Pi.single ((), Fin.last o) 1) hZ' hw fun _ l => hr l
  have h1 := low.trans (unit_label_weight_identity h_loc_11991.2 hZ' r (int_cast_is_unit hrk o) _)
  have h2 := (witt_weighted_unit_coefficient_estimate hξ.2 int_109 (w ()) r hk₀ (Nat.succ_ne_zero o) hr ⟨o, ho⟩ (by simp)).trans
    (unit_label_weight_identity hξ.2 int_109 r (int_cast_is_unit hrk m) _)
  have e : (fun ω => ∑ β, (r β : ZMod (p ^ (o + 1))) * PrimeLocalAnalysis.dist_le_of_rare_residue_error p (o + 1) (Z β ω)) =
      fun ω => PrimeLocalAnalysis.dist_le_of_rare_residue_error p (o + 1) (∑ β, (r β : ZMod (p ^ (m + 1))) * Z β ω) :=
    funext fun ω => (reduce_sum_zmod_mul (by omega) r fun β => Z β ω).symm
  rw [e] at h1
  exact h1.trans ((rare_residue_error_bound S U ok.pf ho (siegel_uniformization_linear_combination int_109 r (int_cast_is_unit hrk m))).trans h2.symm)

end w_arith.AllDegreesForm_1.ExactFibreBounds

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.ExactFibreBounds
open Ari_102 Ari_102.number_field_zeta_condition MetricCone Ari_102.Pri_101 w_arith.AllDegreesForm_1
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform weighted_polynomial_submodule_of_lattice_pairs fib_100 lie_preservation_equations prime_measure_space_2 CommonMeasureFamily Core)

namespace modular_truncation_step

variable {p : ℕ}

def bool_nat_embedding : Bool ↪ ℕ := ⟨Bool.toNat, fun a b h => by cases a <;> cases b <;> simp_all⟩

@[simp] theorem bool_weight_false : bool_nat_embedding false = 0 := rfl

@[simp] theorem bool_weight_true : bool_nat_embedding true = 1 := rfl

theorem sum_eq_single_of_eq_neutral {m : ℕ} (l : Bool) :
    (∑ k : Bool, (if k = l then 1 else 0 : ZMod (p ^ (m + 1))) • lie_preservation_equations (bool_nat_embedding k) : weighted_polynomial_submodule_of_lattice_pairs p m) =
        lie_preservation_equations (bool_nat_embedding l) := by
  cases l <;> simp

theorem binary_residue_family_eq {m : ℕ} (ι : ℕ ↪ ℕ) (l : Bool) :
    Function.update (fun k : Bool => exists_valuation_comparison_family ι (lie_preservation_equations (bool_nat_embedding k) : weighted_polynomial_submodule_of_lattice_pairs p m)) l
      (exists_valuation_comparison_family ι (∑ k : Bool, (if k = l then 1 else 0 : ZMod (p ^ (m + 1))) • lie_preservation_equations (bool_nat_embedding k) :
               weighted_polynomial_submodule_of_lattice_pairs p m)) =
      binary_residue_family (exists_valuation_comparison_family ι (lie_preservation_equations 0 : weighted_polynomial_submodule_of_lattice_pairs p m)) (exists_valuation_comparison_family ι (lie_preservation_equations 1 : weighted_polynomial_submodule_of_lattice_pairs p m)) 0 := by
  funext b ω
  cases l <;> cases b <;> simp [binary_residue_family, Function.update]

theorem uniformization_reindex [Fact p.Prime] {m : ℕ} (ι : ℕ ↪ ℕ) :
    siegel_uniformization_1 (fun ω b => binary_residue_family (exists_valuation_comparison_family ι (lie_preservation_equations 0 : weighted_polynomial_submodule_of_lattice_pairs p m)) (exists_valuation_comparison_family ι (lie_preservation_equations 1 : weighted_polynomial_submodule_of_lattice_pairs p m)) 0 b ω) := by
  have h := (uniformization_of_basis_images (ι := ι) (1 : fib_100 p m) 2).comp
    (PrimeLocalAnalysis.uniform_fibers_of_equiv (Equiv.arrowCongr finTwoEquiv (Equiv.refl (ZMod (p ^ (m + 1))))))
  convert h using 1
  funext ω b
  cases b <;> simp [binary_residue_family, PrimeLocalAnalysis.exists_fraction_of_adjoin_eq, Equiv.arrowCongr, finTwoEquiv]

variable [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W}

theorem linearized_chart_eq_diagonal (S : DerivationEmbeddingInvariance D) {γ : ℝ → ℝ≥0} (hγ : InseparableResidueComparison p γ) (lam : ℝ≥0) {m : ℕ} (ι : ℕ ↪ ℕ)
    {u : weighted_polynomial_submodule_of_lattice_pairs p m}
    (hu : matrix_absolute_value_condition_1 u) : S.blo_106 γ lam ι (map_aeval_eq_zero_of_ker_le u) = S.G γ (m + 1) (m + 1) (exists_valuation_comparison_family ι u) := by
  rw [show map_aeval_eq_zero_of_ker_le u = homogeneous_gluing_base_change u (m + 1) from (gluing_at_succ u).symm, S.submodule_constructions_eq_of_fg (homogeneous_base_change_fg _ _), S.gluing_component_eq_comparison hγ hu le_rfl]

end modular_truncation_step

open modular_truncation_step in
theorem modular_truncation : modular_truncation_step := by
  intro h_arg_7816 hz p _ _ W _ D S U lam m hU hI ok o ho ξ coordinate_values ι coordinate_coefficient_family hξ h_loc_11991 h_loc_10644 h_linIndep_45 hunif
  classical
  have eva_108 : ∀ a b, signed_matrix_term p a ι 1 ≠ signed_matrix_term p b ι 0 := fun a b e => by
    have := ι.injective (congrArg Prod.snd e)
    simp at this
  set X := exists_valuation_comparison_family ι (lie_preservation_equations 1 : weighted_polynomial_submodule_of_lattice_pairs p m)
  have h_mem_1674 : PrimeLocalAnalysis.siegel_uniformization_1 coordinate_coefficient_family := by
    have := (PrimeLocalAnalysis.joint_iff_marginals_and_independence.1 hunif).1 false
    convert this using 1
    funext ω
    simp [binary_residue_family]
  obtain ⟨I, hI1, h_arg_1678⟩ := h_linIndep_45
  obtain ⟨h, h_loc_25116, hh⟩ := PrimeLocalAnalysis.conj (Z := exists_valuation_comparison_family ι (lie_preservation_equations 0 : weighted_polynomial_submodule_of_lattice_pairs p m)) (Z' := coordinate_coefficient_family)
      (I := insert (signed_matrix_term p m ι 0) I)
    (depends_on_of_index_mem (Finset.mem_insert_self _ _))
        (h_arg_1678.mono (Finset.coe_subset.2 (Finset.subset_insert _ _)))
    (PrimeLocalAnalysis.FiniteMeasureModels.uniformizations_equivalent (uniformization_of_residue_condition weighted_integer_admissible) h_mem_1674)
  have exists_normalized_moment_derivative : Disjoint ({signed_matrix_term p m ι 1} : Finset prime_measure_index) (insert (signed_matrix_term p m ι 0) I) := by
    simp [hI1, eva_108]
  have hX : PrimeLocalAnalysis.prime_power_lift_condition_reindex h X = X :=
    PrimeLocalAnalysis.Renaming.reindex_eq_self_of_depends_on h_loc_25116 exists_normalized_moment_derivative.symm (depends_on_of_index_mem (Finset.mem_singleton_self _))
  obtain ⟨N, hN, height_linear_forms_le, hdn⟩ := hξ.1.2 ι bool_nat_embedding true (fun k => if k = true then 1 else 0) (by simp)
  rw [binary_residue_family_eq] at hN
  have hM := h_arg_7816 p W (m + 1) (S.exists_simultaneous_valuation_witness (recursive_weight_bound U) (m + 1)) ξ _ true N h (uniformization_reindex ι)
    (fun a => (S.moment_bounds_of_normalization ok.pf ok.le).modular_action_equivariance _ a h (uniformization_reindex ι))
        (fun w a hw => hξ.2.modular_action_equivariance _ w a h (uniformization_reindex ι) hw) hN
  have heq : (fun α => PrimeLocalAnalysis.prime_power_lift_condition_reindex h (binary_residue_family (exists_valuation_comparison_family ι (lie_preservation_equations 0 : weighted_polynomial_submodule_of_lattice_pairs p m)) X 0 α)) =
      binary_residue_family coordinate_coefficient_family X 0 := by
    funext b ω
    cases b
    · simpa [binary_residue_family] using congrFun hh ω
    · simpa [binary_residue_family] using congrFun hX ω
  rw [heq] at hM
  refine ⟨⟨Sig_100.map (W.ratio_multiplier_eq h) N, hM, ?_, ?_⟩, ?_⟩
  · change h • N.up = _
    rw [height_linear_forms_le, sum_eq_single_of_eq_neutral, bool_weight_true, linearized_chart_eq_diagonal S ok.pf lam ι weighted_integer_admissible,
      (S.equivariant_filtration_of_le ok.pf le_rfl).eqv h _ (uniformization_of_residue_condition weighted_integer_admissible)]
    exact congrArg _ hX
  · change h • N.exi_145 = _
    rw [hdn]
    exact (hz p W D S U lam m ι 1 hU hI ok).2 h _ h_loc_25116 exists_normalized_moment_derivative
  have h_loc_19557 : PrimeLocalAnalysis.siegel_uniformization_1 fun ω => PrimeLocalAnalysis.dist_le_of_rare_residue_error p (o + 1) (X ω) := by
    have := (PrimeLocalAnalysis.joint_iff_marginals_and_independence.1 (uniformization_reduce_pow hunif
        (k := fun _ => o + 1) fun _ => by omega)).1 true
    simpa [binary_residue_family] using this
  obtain ⟨h', h_arg_1326, hh'⟩ := PrimeLocalAnalysis.conj (Z := exists_valuation_comparison_family ι (lie_preservation_equations 1 : weighted_polynomial_submodule_of_lattice_pairs p o))
      (Z' := fun ω => PrimeLocalAnalysis.dist_le_of_rare_residue_error p (o + 1) (X ω))
    (I := {signed_matrix_term p o ι 1, signed_matrix_term p m ι 1}) (depends_on_of_index_mem (by simp))
    (fun x y hxy => congrArg (PrimeLocalAnalysis.dist_le_of_rare_residue_error p (o + 1))
        (depends_on_of_index_mem (I := {signed_matrix_term p o ι 1, signed_matrix_term p m ι 1}) (by simp) hxy))
    (PrimeLocalAnalysis.FiniteMeasureModels.uniformizations_equivalent (uniformization_of_residue_condition weighted_integer_admissible) h_loc_19557)
  have has_deriv_at_linear_mul_difference : Disjoint ({signed_matrix_term p o ι 0} : Finset prime_measure_index) {signed_matrix_term p o ι 1, signed_matrix_term p m ι 1} := by
    simp [fun a b => (eva_108 a b).symm]
  have h_loc_1940 : PrimeLocalAnalysis.prime_power_lift_condition_reindex h' (exists_valuation_comparison_family ι (lie_preservation_equations 0 : weighted_polynomial_submodule_of_lattice_pairs p o)) = exists_valuation_comparison_family ι (lie_preservation_equations 0 : weighted_polynomial_submodule_of_lattice_pairs p o) :=
    PrimeLocalAnalysis.Renaming.reindex_eq_self_of_depends_on h_arg_1326 has_deriv_at_linear_mul_difference.symm (depends_on_of_index_mem (Finset.mem_singleton_self _))
  obtain ⟨N', hN', h_loc_20714, h_le_6431⟩ := h_loc_11991.1.2 ι bool_nat_embedding false (fun k => if k = false then 1 else 0)
      (by simp)
  rw [binary_residue_family_eq] at hN'
  have hM' := h_arg_7816 p W (o + 1) (S.exists_simultaneous_valuation_witness (recursive_weight_bound U) (o + 1)) coordinate_values _ false N' h' (uniformization_reindex ι)
    (fun a => (S.moment_bounds_of_normalization ok.pf ok.le).modular_action_equivariance _ a h' (uniformization_reindex ι))
    (fun w a hw => h_loc_11991.2.modular_action_equivariance _ w a h' (uniformization_reindex ι) hw) hN'
  have heq' : (fun α => PrimeLocalAnalysis.prime_power_lift_condition_reindex h'
      (binary_residue_family (exists_valuation_comparison_family ι (lie_preservation_equations 0 : weighted_polynomial_submodule_of_lattice_pairs p o)) (exists_valuation_comparison_family ι (lie_preservation_equations 1 : weighted_polynomial_submodule_of_lattice_pairs p o)) 0 α)) =
      fun b ω => PrimeLocalAnalysis.dist_le_of_rare_residue_error p (o + 1) (binary_residue_family coordinate_coefficient_family X 0 b ω) := by
    funext b ω
    cases b
    · simpa [binary_residue_family] using (congrFun h_loc_1940 ω).trans (congrFun h_loc_10644 ω).symm
    · simpa [binary_residue_family] using congrFun hh' ω
  rw [heq'] at hM'
  refine ⟨Sig_100.map (W.ratio_multiplier_eq h') N', hM', ?_, ?_⟩
  · change h' • N'.up = _
    rw [h_loc_20714, sum_eq_single_of_eq_neutral, bool_weight_false, linearized_chart_eq_diagonal S ok.pf lam ι weighted_integer_admissible,
      (S.equivariant_filtration_of_le ok.pf le_rfl).eqv h' _ (uniformization_of_residue_condition weighted_integer_admissible), h_loc_1940]
  · change h' • N'.exi_145 = _
    rw [h_le_6431]
    exact (hz p W D S U lam o ι 0 hU hI ok).2 h' _ h_arg_1326 has_deriv_at_linear_mul_difference

end w_arith.AllDegreesForm_1.ExactFibreBounds

end

end
