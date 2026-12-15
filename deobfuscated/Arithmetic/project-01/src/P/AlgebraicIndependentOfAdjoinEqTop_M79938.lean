import P.GradedFractionGenerators_M58596
import P.ExistsGeometricBoundOfGenerators_M57893
import P.LocalOrbitComparison_M26824
import P.MapZetaRatioInvAction_M57996

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.fib_100.bounded_integral_flat_relation
open Matrix finite_scale_index.L finite_scale_index.IsHypersurfacePresentation
open finite_scale_index.local_approximation_bound (int_mul_vec_cast_rat)
open MatrixSubmoduleGeometry (pairing_condition_of_abs_det_le)
variable {n : ℕ} {U V W : RootCorootAxioms n} {X Y : ℕ}

theorem exists_simple_lie_algebra_realization (p : Polynomial ℕ) : ∃ c, ∀ x, p.eval x ≤ (x + 2) ^ c := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨a, ha⟩ := hp
    obtain ⟨b, hb⟩ := hq
    refine ⟨a + b + 1, fun x => ?_⟩
    have := (ha x).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right a b))
    have := (hb x).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_left b a))
    rw [Polynomial.eval_add, pow_succ, mul_add]
    omega
  | monomial k a =>
    refine ⟨a + k, fun x => ?_⟩
    rw [Polynomial.eval_monomial, pow_add]
    exact Nat.mul_le_mul (Nat.lt_pow_self (by omega)).le (Nat.pow_le_pow_left (by omega) k)

theorem mono (h : finite_index_span_condition U X) (l : X ≤ Y) : finite_index_span_condition U Y := le_trans h (Submodule.span_mono
  fun _ ⟨m, a, e, b⟩ => ⟨m, a, e, fun i => (b i).trans (Int.ofNat_le.2 l)⟩)
theorem ana_100 (h : finite_index_span_condition U X) (k : finite_index_span_condition V X) : finite_index_span_condition (U ⊔ V) X :=
  sup_le (le_trans h (Submodule.span_mono fun _ m => ⟨Submodule.mem_sup_left m.1, m.2⟩))
    (le_trans k (Submodule.span_mono fun _ m => ⟨Submodule.mem_sup_right m.1, m.2⟩))
theorem algebraic_independent_of_adjoin_eq_top (h : finite_index_span_condition U X) (k : ∀ a, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a ∈ U → (∀ i, |a i| ≤ X) → prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a ∈ W) : U ≤ W :=
  le_trans h (Submodule.span_le.2 (by rintro _ ⟨m, a, rfl, b⟩; exact k a m b))
theorem norm_sq_mul_pow_le_sum_of_squares {f g : Fin n → ℤ} {a b : ℕ} (hf : ∀ i, |f i| ≤ a) (hg : ∀ i, |g i| ≤ b) : |∑ i, f i * g i| ≤ (n * (a * b) : ℕ) := by
  have := MatrixSubmoduleGeometry.Z.abs_sum_smul_matrix_apply_le (f := f) (g := g) (a := a) (b := b) (fun i => by exact_mod_cast hf i) fun i => by exact_mod_cast hg i
  rw [Fintype.card_fin] at this
  exact_mod_cast this

def CutOutInWeight_1 (U : RootCorootAxioms n) (X : ℕ) : Prop := ∃ S : Set (complex_coordinate_condition n ℤ), (∀ s ∈ S, ∀ i, |s i| ≤ X) ∧ ∀ x, x ∈ U ↔ ∀ s ∈ S, x ⬝ᵥ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero s = 0
theorem local_bound_matrix_image (n : ℕ) : ∃ c, ∀ (W : RootCorootAxioms n) X, CutOutInWeight_1 W X → finite_index_span_condition W ((X + 2) ^ c) := by
  obtain ⟨c, H⟩ := MatrixSubmoduleGeometry.Z.map_zeta_ratio_inv_action (Fin n)
  refine ⟨c, fun W X ⟨S, b, e⟩ x hx => ?_⟩
  have t : ∀ (A : transform_compatible n ℚ) s, (A * diagonal s).trace = A.diag ⬝ᵥ s := fun A s => by simp [trace, dotProduct]
  have := (H (Submodule.span ℚ ((fun s => diagonal (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero s)) '' S)) X X.cast_nonneg (Submodule.span_mono (by
    rintro _ ⟨s, m, rfl⟩
    refine ⟨Submodule.subset_span ⟨s, m, rfl⟩, diagonal s, (diagonal_map Int.cast_zero).symm, fun i j => ?_⟩
    rw [diagonal_apply]
    split_ifs
    · exact_mod_cast b s m i
    · simp))).1 (show diagonal x ∈ MatrixSubmoduleGeometry.coordinate_eq_zero_of_single_mem_span _ from fun _ => MatrixSubmoduleGeometry.Z.trace_mul_eq_zero_of_mem_span (by
      rintro _ ⟨s, m, rfl⟩
      rw [t, diag_diagonal]
      exact (e x).1 hx s m))
  rw [← diag_diagonal x]
  refine Submodule.mem_comap.1 ((Submodule.span_le (p := Submodule.comap (diagLinearMap _ ℚ ℚ) _)).2 ?_ this)
  rintro _ ⟨m, z, rfl, b'⟩
  exact Submodule.subset_span ⟨(e _).2 fun s k => (t (pairing_condition_of_abs_det_le z) (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero s)).symm.trans (m _ (Submodule.subset_span ⟨s, k, rfl⟩)), z.diag, rfl,
    fun i => by exact_mod_cast b' i i⟩
def dot_singleton_coordinate (x : complex_coordinate_condition n ℚ) : RootCorootAxioms n := LinearMap.ker (dotProductBilin ℚ ℚ x)
theorem mat_100 (n : ℕ) : ∃ c, ∀ (V : RootCorootAxioms n) X, finite_index_span_condition V X → CutOutInWeight_1 V ((X + 2) ^ c) := by
  obtain ⟨c, H⟩ := local_bound_matrix_image n
  refine ⟨c, fun V X h => ?_⟩
  have m : ∀ w, w ∈ ⨅ x ∈ V, dot_singleton_coordinate x ↔ ∀ x ∈ V, x ⬝ᵥ w = 0 := fun w => by simp only [Submodule.mem_iInf]; rfl
  have := H _ X ⟨{a | prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a ∈ V ∧ ∀ i, |a i| ≤ X}, fun _ => And.right, fun w => (m w).trans
    ⟨fun k s q => (dotProduct_comm _ _).trans (k _ q.1), fun k x q => (dotProduct_comm _ _).trans
      (algebraic_independent_of_adjoin_eq_top (W := dot_singleton_coordinate w) h (fun a p b => k a ⟨p, b⟩) q)⟩⟩
  refine ⟨{a | (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a ∈ ⨅ x ∈ V, dot_singleton_coordinate x) ∧ ∀ i, |a i| ≤ ((X + 2) ^ c : ℕ)}, fun _ => And.right,
    fun x => ⟨fun q s k => (m _).1 k.1 x q, fun k => by_contra fun q => ?_⟩⟩
  obtain ⟨f, f1, f2⟩ := Submodule.exists_dual_map_eq_bot_of_notMem q inferInstance
  have e : ∀ y, y ⬝ᵥ (fun i => f fun j => if i = j then 1 else 0) = f y := fun y => (f.pi_apply_eq_sum_univ y).symm
  exact f1 ((e x).symm.trans (algebraic_independent_of_adjoin_eq_top (W := dot_singleton_coordinate x) this (fun a p b => k a ⟨p, b⟩)
    ((m _).2 fun y q => (e y).trans (f2.le (Submodule.mem_map_of_mem q)))))

variable {D : IsHypersurfacePresentation}
theorem adjoint_int_cast (a : complex_coordinate_condition D.n ℤ) : ad D.L ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a) = pairing_condition_of_abs_det_le (ad D.L ℤ a) := by
  ext p q
  simp only [ad, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, pairing_condition_of_abs_det_le, Matrix.sum_apply, map_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul, Int.cast_id]
theorem mem_centralizer_bot_iff {U V : RootCorootAxioms D.n} {z : complex_coordinate_condition D.n ℚ} : z ∈ transcendental_div_of_algebraic_independent D U V ↔ ∀ x ∈ U, ad D.L ℚ x *ᵥ z ∈ V := by
  simp only [transcendental_div_of_algebraic_independent, Submodule.mem_iInf]; rfl
theorem exists_adjoint_entry_bound (D : IsHypersurfacePresentation) : ∃ C : ℕ, ∀ (a : complex_coordinate_condition D.n ℤ) (X : ℕ), (∀ i, |a i| ≤ X) → ∀ i j, |ad D.L ℤ a i j| ≤ (D.n * (X * C) : ℕ) := by
  obtain ⟨C, h⟩ := Finite.exists_le fun p : Fin D.n × Fin D.n × Fin D.n => (D.L.c p.1 p.2.1 p.2.2).natAbs
  refine ⟨C, fun a X b i j => ?_⟩
  rw [ad, Matrix.sum_apply]
  exact norm_sq_mul_pow_le_sum_of_squares b fun l => (Int.natCast_natAbs _).symm.trans_le (Int.ofNat_le.2 (h (l, i, j)))

theorem den (D : IsHypersurfacePresentation) : ∃ C c : ℕ, ∀ U X y, finite_index_span_condition U X → D.lie_subspace_compatible U y →
    ∃ N ≤ (D.n * (X * C) + 2) ^ c * (scaled_mul_mem_filtration D.L ℤ).det.natAbs ^ 2, D.subalgebra_compatibility U N := by
  obtain ⟨C, hC⟩ := exists_adjoint_entry_bound D
  obtain ⟨c, H⟩ := MatrixSubmoduleGeometry.Z.map_zeta_ratio_inv_action (Fin D.n)
  refine ⟨C, c, fun U X y h o => ?_⟩
  obtain ⟨N, ⟨is_compatible_lie_extension, d⟩, b⟩ := (H (U.map (matrix_to_derivation_polynomial D.L ℚ)) (D.n * (X * C) : ℕ) (Nat.cast_nonneg _) (Submodule.map_le_iff_le_comap.2
    (algebraic_independent_of_adjoin_eq_top h fun a m b => Submodule.subset_span ⟨⟨_, m, rfl⟩, _, adjoint_int_cast a, fun i j => by exact_mod_cast hC a X b i j⟩))).2 (by
      rintro _ ⟨w, m, rfl⟩ k
      rw [local_approximation_bound.eq_zero_of_residue_pairings o m fun a q => (dot_killing_mul_vec_eq_trace_2 _ _).trans (k _ ⟨a, q, rfl⟩), map_zero])
  have com_109 : ((scaled_mul_mem_filtration D.L ℤ).det : ℚ) ≠ 0 := (Int.cast_det _).trans_ne (killing_det_ne_zero (R := ℚ) D.mem)
  refine ⟨N * _, Nat.mul_le_mul_right _ (by exact_mod_cast b),
    mul_pos is_compatible_lie_extension (pow_pos (Int.natAbs_pos.2 (Int.cast_ne_zero.1 com_109)) 2), fun a => ?_⟩
  obtain ⟨B, ⟨w, m, e⟩, k⟩ := d (ad D.L ℤ a)
  have e1 : prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (fun i => (ad D.L ℤ (Pi.single i 1) * B).trace) = pairing_condition_of_abs_det_le (scaled_mul_mem_filtration D.L ℤ) *ᵥ w := funext fun i => by
    have := dot_killing_mul_vec_eq_trace_2 (L := D.L) (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (Pi.single i 1)) w
    rw [adjoint_int_cast, ad_eq_structure_matrix w, e, MatrixSubmoduleGeometry.Z.trace_mul_cast, show prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (Pi.single i 1) = Pi.single i 1 from funext fun j => by
      simp [prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, Pi.single_apply], single_one_dotProduct] at this
    exact this.symm
  have e2 : prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (((scaled_mul_mem_filtration D.L ℤ).det • (scaled_mul_mem_filtration D.L ℤ).adjugate) *ᵥ fun i => (ad D.L ℤ (Pi.single i 1) * B).trace) =
      ((scaled_mul_mem_filtration D.L ℤ).det : ℚ) ^ 2 • w := by
    have := congrArg (Int.castRingHom ℚ).mapMatrix (smul_mul_assoc (scaled_mul_mem_filtration D.L ℤ).det (scaled_mul_mem_filtration D.L ℤ).adjugate (scaled_mul_mem_filtration D.L ℤ))
    rw [adjugate_mul, map_mul, map_zsmul _ _ (_ • 1), map_zsmul _ _ 1, map_one] at this
    rw [int_mul_vec_cast_rat, e1, mulVec_mulVec]
    refine (congrArg (· *ᵥ w) this).trans ?_
    simp only [smul_mulVec, one_mulVec, pow_two, mul_smul, Int.cast_smul_eq_zsmul]
  refine ⟨_, e2 ▸ U.smul_mem _ m, fun x q => ?_⟩
  have := k _ ⟨x, q, rfl⟩
  rw [← adjoint_int_cast, ← e, ad_eq_structure_matrix, ← map_smul, ← map_sub, ← ad_eq_structure_matrix, ← ad_eq_structure_matrix, ← dot_killing_mul_vec_eq_trace_2] at this
  rw [e2, Nat.cast_mul, Nat.cast_pow, Nat.cast_natAbs, Int.cast_abs, sq_abs, mul_comm, mul_smul, ← smul_sub, smul_dotProduct,
    this, smul_zero]

open Polynomial in
theorem cont_diff_at_smul_fderiv_apply : stabilizer_lift_compatibility := fun D => by
  obtain ⟨a, ha⟩ := local_bound_matrix_image D.n
  obtain ⟨b, hb⟩ := mat_100 D.n
  obtain ⟨e, he⟩ := exists_adjoint_entry_bound D
  obtain ⟨f, g, hd⟩ := den D
  obtain ⟨c, H⟩ := exists_simple_lie_algebra_realization ((C D.n * (Polynomial.X * C f) + 2) ^ g * C ((scaled_mul_mem_filtration D.L ℤ).det.natAbs ^ 2) + ((Polynomial.X + 2) ^ b + 2) ^ a +
    (C D.n * ((Polynomial.X + 2) ^ b * (C D.n * (Polynomial.X * C e))) + 2) ^ a)
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat] at H
  refine ⟨c, fun U X h => ⟨fun y o => (hd U X y h o).imp fun N k => ⟨by have := H X; omega, k.2⟩, fun V h' => ?_⟩⟩
  obtain ⟨S, s1, s2⟩ := hb U X h
  obtain ⟨T, t1, t2⟩ := hb V X h'
  refine ⟨mono (ha _ ((X + 2) ^ b) ⟨S ∪ T, fun s m => m.elim (s1 s) (t1 s), fun x => ?_⟩) (by have := H X; omega),
    mono (ha _ (D.n * ((X + 2) ^ b * (D.n * (X * e)))) ⟨Set.image2 (fun s a => s ᵥ* ad D.L ℤ a) T
      {a | prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a ∈ U ∧ ∀ i, |a i| ≤ X}, ?_, fun z => ?_⟩) (by have := H X; omega)⟩
  · rw [Submodule.mem_inf, s2, t2, Set.forall_mem_union]
  · rintro _ ⟨s, m, a, q, rfl⟩ i
    exact norm_sq_mul_pow_le_sum_of_squares (t1 s m) fun l => he a X q.2 l i
  · have : ∀ s a, z ⬝ᵥ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (s ᵥ* ad D.L ℤ a) = (ad D.L ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a) *ᵥ z) ⬝ᵥ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero s := fun s a => by
      rw [← mulVec_transpose, int_mul_vec_cast_rat, dotProduct_mulVec, ← mulVec_transpose, adjoint_int_cast]
      rfl
    simp only [mem_centralizer_bot_iff, Set.forall_mem_image2, this]
    refine ⟨fun k s m a q => (t2 _).1 (k _ q.1) s m, fun k x q => ?_⟩
    rw [ad_mul_vec_eq_neg_swap]
    exact neg_mem (algebraic_independent_of_adjoin_eq_top (W := V.comap (ad D.L ℚ z).mulVecLin) h (fun a p r => by
      rw [Submodule.mem_comap, mulVecLin_apply, ad_mul_vec_eq_neg_swap]; exact neg_mem ((t2 _).2 fun s m => k s m a ⟨p, r⟩)) q)

end finite_scale_index.fib_100.bounded_integral_flat_relation
