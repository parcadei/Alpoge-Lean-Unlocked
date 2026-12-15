module
public import P.SiegelTransformActionLaws_M48005
public import P.DifferentiableThetaValue_M59562

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Matrix Complex

variable {g : ℕ}

def theta_phase_2 (τ : Matrix (Fin g) (Fin g) ℂ) (α β z : Fin g → ℂ) : ℂ :=
  ∑' n : Fin g → ℤ, exp (Real.pi * I * ((complex_of_integer_vector n + α) ⬝ᵥ τ *ᵥ (complex_of_integer_vector n + α)) +
    2 * Real.pi * I * ((complex_of_integer_vector n + α) ⬝ᵥ (z + β)))

def grid_point (M : ℕ) (a : Fin g → Fin M) : Fin g → ℂ := fun j => ((a j : ℕ) : ℂ) / M

theorem theta_value_eq_phase (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ)
    (c : Der_100 g M) :
    the_102 M τ z c = theta_phase_2 τ (grid_point M c.1) (grid_point M c.2) z := by
  unfold the_102 theta_phase_2
  rfl

theorem theta_phase_add_integer_left (τ : Matrix (Fin g) (Fin g) ℂ) (α β z : Fin g → ℂ)
    (k : Fin g → ℤ) : theta_phase_2 τ (α + complex_of_integer_vector k) β z = theta_phase_2 τ α β z := by
  unfold theta_phase_2
  have key := (Equiv.addRight k).tsum_eq (fun n : Fin g → ℤ =>
    exp (Real.pi * I * ((complex_of_integer_vector n + α) ⬝ᵥ τ *ᵥ (complex_of_integer_vector n + α)) +
      2 * Real.pi * I * ((complex_of_integer_vector n + α) ⬝ᵥ (z + β))))
  simp only [Equiv.coe_addRight] at key
  rw [← key]
  congr 1
  ext n
  have : complex_of_integer_vector (n + k) + α = complex_of_integer_vector n + (α + complex_of_integer_vector k) := by
    ext j; simp [complex_of_integer_vector]; ring
  rw [this]

theorem theta_phase_integer_translation (τ : Matrix (Fin g) (Fin g) ℂ) (α β z : Fin g → ℂ)
    (l : Fin g → ℤ) : theta_phase_2 τ α (β + complex_of_integer_vector l) z =
      exp (2 * Real.pi * I * (α ⬝ᵥ complex_of_integer_vector l)) * theta_phase_2 τ α β z := by
  unfold theta_phase_2
  rw [← tsum_mul_left]
  congr 1
  ext n
  rw [← Complex.exp_add]
  have hint : exp (2 * Real.pi * I * (complex_of_integer_vector n ⬝ᵥ complex_of_integer_vector l)) = 1 := by
    rw [Complex.exp_eq_one_iff]
    refine ⟨∑ j, n j * l j, ?_⟩
    simp only [complex_of_integer_vector, dotProduct]
    push_cast
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => by ring
  calc _ = exp (Real.pi * I * ((complex_of_integer_vector n + α) ⬝ᵥ τ *ᵥ (complex_of_integer_vector n + α)) +
        2 * Real.pi * I * ((complex_of_integer_vector n + α) ⬝ᵥ (z + β)) +
        2 * Real.pi * I * (α ⬝ᵥ complex_of_integer_vector l)) *
        exp (2 * Real.pi * I * (complex_of_integer_vector n ⬝ᵥ complex_of_integer_vector l)) := by
          rw [← Complex.exp_add]; congr 1
          simp only [dotProduct_add, add_dotProduct]; ring
    _ = _ := by rw [hint, mul_one]; congr 1; ring

theorem dot_mul_vec_comm_of_symm {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm)
    (v w : Fin g → ℂ) : v ⬝ᵥ τ *ᵥ w = w ⬝ᵥ τ *ᵥ v := by
  rw [dotProduct_mulVec, dotProduct_comm, ← mulVec_transpose, hτ.eq]

theorem theta_phase_translate {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm)
    (α β z : Fin g → ℂ) : theta_phase_2 τ α β z =
      exp (Real.pi * I * (α ⬝ᵥ τ *ᵥ α) + 2 * Real.pi * I * (α ⬝ᵥ (z + β))) *
        theta_phase_2 τ 0 0 (z + τ *ᵥ α + β) := by
  unfold theta_phase_2
  rw [← tsum_mul_left]
  congr 1
  ext n
  rw [← Complex.exp_add]
  congr 1
  have h := dot_mul_vec_comm_of_symm hτ α (complex_of_integer_vector n)
  simp only [add_zero, dotProduct_add, add_dotProduct, mulVec_add] at h ⊢
  rw [h]
  ring

theorem theta_phase_add_integer (τ : Matrix (Fin g) (Fin g) ℂ) (α β z : Fin g → ℂ)
    (n : Fin g → ℤ) : theta_phase_2 τ α β (z + complex_of_integer_vector n) =
      exp (2 * Real.pi * I * (α ⬝ᵥ complex_of_integer_vector n)) * theta_phase_2 τ α β z := by
  rw [← theta_phase_integer_translation]
  have hz : z + complex_of_integer_vector n + β = z + (β + complex_of_integer_vector n) := by abel
  unfold theta_phase_2
  rw [hz]

theorem theta_phase_add_period {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm)
    (α β z : Fin g → ℂ) (n : Fin g → ℤ) : theta_phase_2 τ α β (z + τ *ᵥ complex_of_integer_vector n) =
      exp (-(Real.pi * I * (complex_of_integer_vector n ⬝ᵥ τ *ᵥ complex_of_integer_vector n)) -
        2 * Real.pi * I * (complex_of_integer_vector n ⬝ᵥ (z + β))) * theta_phase_2 τ α β z := by
  unfold theta_phase_2
  rw [← tsum_mul_left]
  have key := (Equiv.addRight n).tsum_eq (fun m : Fin g → ℤ =>
    exp (-(Real.pi * I * (complex_of_integer_vector n ⬝ᵥ τ *ᵥ complex_of_integer_vector n)) -
        2 * Real.pi * I * (complex_of_integer_vector n ⬝ᵥ (z + β))) *
      exp (Real.pi * I * ((complex_of_integer_vector m + α) ⬝ᵥ τ *ᵥ (complex_of_integer_vector m + α)) +
        2 * Real.pi * I * ((complex_of_integer_vector m + α) ⬝ᵥ (z + β))))
  rw [← key]
  congr 1
  ext m
  simp only [Equiv.coe_addRight]
  rw [← Complex.exp_add]
  congr 1
  have wed_100 : complex_of_integer_vector (m + n) = complex_of_integer_vector m + complex_of_integer_vector n := by
    ext j; simp [complex_of_integer_vector]
  have h1 := dot_mul_vec_comm_of_symm hτ (complex_of_integer_vector m) (complex_of_integer_vector n)
  have h2 := dot_mul_vec_comm_of_symm hτ α (complex_of_integer_vector n)
  rw [wed_100]
  simp only [dotProduct_add, add_dotProduct, mulVec_add]
  rw [h1, h2]
  ring

private lemma theta_lattice_summand_one (τ : Matrix (Fin g) (Fin g) ℂ) (u : Fin g → ℤ) :
    theta_lattice_summand_1 1 τ u = theta_phase_2 τ 0 0 := by
  ext z
  unfold theta_lattice_summand_1 theta_phase_2
  have key := (Equiv.addRight u).tsum_eq (fun m : Fin g → ℤ =>
    exp (Real.pi * I * ((complex_of_integer_vector m + 0) ⬝ᵥ τ *ᵥ (complex_of_integer_vector m + 0)) +
      2 * Real.pi * I * ((complex_of_integer_vector m + 0) ⬝ᵥ (z + 0))))
  rw [← key]
  congr 1
  ext m
  have hw : (fun j => ((m j : ℤ) : ℂ) + ((u j : ℤ) : ℂ) / ((1 : ℕ) : ℂ)) = complex_of_integer_vector (m + u) := by
    ext j; simp [complex_of_integer_vector]
  dsimp only
  rw [hw]
  simp only [Equiv.coe_addRight, Nat.cast_one, mul_one, add_zero]

private lemma range_theta_lattice_summand_one (τ : Matrix (Fin g) (Fin g) ℂ) :
    Set.range (theta_lattice_summand_1 1 τ) = {theta_phase_2 τ 0 0} := by
  ext f
  simp only [Set.mem_range, Set.mem_singleton_iff, theta_lattice_summand_one]
  exact ⟨fun ⟨_, h⟩ => h.symm, fun h => ⟨0, h.symm⟩⟩

theorem quasiperiodic_integer_translation (hlo_136 : mv_polynomial_filtration_condition) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : Siegel_1 τ) (α β : Fin g → ℂ) {f : (Fin g → ℂ) → ℂ} (hf : Differentiable ℂ f)
    (h₁ : ∀ (n : Fin g → ℤ) (z : Fin g → ℂ),
      f (z + complex_of_integer_vector n) = exp (2 * Real.pi * I * (α ⬝ᵥ complex_of_integer_vector n)) * f z)
    (h₂ : ∀ (n : Fin g → ℤ) (z : Fin g → ℂ), f (z + τ *ᵥ complex_of_integer_vector n) =
      exp (-(Real.pi * I * (complex_of_integer_vector n ⬝ᵥ τ *ᵥ complex_of_integer_vector n)) -
        2 * Real.pi * I * (complex_of_integer_vector n ⬝ᵥ (z + β))) * f z) :
    ∃ s : ℂ, ∀ z, f z = s * theta_phase_2 τ α β z := by
  set e : Fin g → ℂ := τ *ᵥ α with he
  set h : (Fin g → ℂ) → ℂ := fun w =>
    exp (-(Real.pi * I * (α ⬝ᵥ e) + 2 * Real.pi * I * (α ⬝ᵥ (w - e)))) * f (w - e - β) with hh
  have hdiff : Differentiable ℂ h := by
    have coefficient_linear_map_3 : Differentiable ℂ fun w : Fin g → ℂ => α ⬝ᵥ (w - e) := by
      unfold dotProduct; fun_prop
    have hf' : Differentiable ℂ fun w : Fin g → ℂ => f (w - e - β) :=
      hf.comp ((differentiable_id.sub_const e).sub_const β)
    exact ((coefficient_linear_map_3.const_mul _).const_add _).neg.cexp.mul hf'
  have h_loc_9611 : theta_transformation_law_2 1 τ h := by
    refine ⟨hdiff, fun m w => ⟨?_, ?_⟩⟩
    · have hw : w + complex_of_integer_vector m - e - β = (w - e - β) + complex_of_integer_vector m := by abel
      simp only [hh, hw, h₁, ← mul_assoc, ← Complex.exp_add]
      congr 2
      simp only [dotProduct_add, dotProduct_sub]
      ring_nf
    · have hw : w + τ *ᵥ complex_of_integer_vector m - e - β = (w - e - β) + τ *ᵥ complex_of_integer_vector m := by abel
      have hs := dot_mul_vec_comm_of_symm hτ.1 α (complex_of_integer_vector m)
      simp only [hh, hw, h₂, ← mul_assoc, ← Complex.exp_add]
      congr 1
      simp only [he, dotProduct_add, dotProduct_sub, sub_add_cancel, Nat.cast_one, mul_one]
      rw [hs]
      ring_nf
  have hmem := hlo_136 g 1 τ one_pos hτ h h_loc_9611
  rw [range_theta_lattice_summand_one, Submodule.mem_span_singleton] at hmem
  obtain ⟨s, hs⟩ := hmem
  refine ⟨s, fun z => ?_⟩
  have hz := congrFun hs (z + e + β)
  have hz' : z + e + β - e - β = z := by abel
  simp only [Pi.smul_apply, smul_eq_mul, hh, hz'] at hz
  rw [theta_phase_translate hτ.1, ← he, mul_left_comm, hz, ← mul_assoc,
    ← Complex.exp_add]
  have : z + e + β - e = z + β := by abel
  rw [this]
  simp


def prime_local_projector (M : ℕ) (hM : 0 < M) (u : Fin g → ℤ) : Fin g → Fin M := fun j =>
  ⟨(u j % (M : ℤ)).toNat, by
    have h1 := Int.emod_nonneg (u j) (by exact_mod_cast hM.ne' : (M : ℤ) ≠ 0)
    have h2 := Int.emod_lt_of_pos (u j) (by exact_mod_cast hM : (0 : ℤ) < M)
    omega⟩

private lemma cast_local_projector_eq_mod (M : ℕ) (hM : 0 < M) (u : Fin g → ℤ) (j : Fin g) :
    (((prime_local_projector M hM u j : ℕ)) : ℂ) = ((u j % (M : ℤ) : ℤ) : ℂ) := by
  have h1 := Int.emod_nonneg (u j) (by exact_mod_cast hM.ne' : (M : ℤ) ≠ 0)
  have h : (((u j % (M : ℤ)).toNat : ℕ) : ℤ) = u j % (M : ℤ) := Int.toNat_of_nonneg h1
  simp only [prime_local_projector]
  exact_mod_cast congrArg (Int.cast : ℤ → ℂ) h

private lemma grid_point_add_integer_vector (M : ℕ) (hM : 0 < M) (u : Fin g → ℤ) :
    (fun j => (u j : ℂ) / M) =
      grid_point M (prime_local_projector M hM u) + complex_of_integer_vector (fun j => u j / (M : ℤ)) := by
  ext j
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have hu : ((u j : ℤ) : ℂ) = ((u j % (M : ℤ) : ℤ) : ℂ) + (M : ℂ) * ((u j / (M : ℤ) : ℤ) : ℂ) := by
    exact_mod_cast (Int.emod_add_mul_ediv (u j) (M : ℤ)).symm
  rw [Pi.add_apply]
  simp only [grid_point, complex_of_integer_vector, cast_local_projector_eq_mod]
  rw [hu]
  field_simp

theorem grid_point_dot_integer_vector (M : ℕ) (hM : 0 < M) (τ : Matrix (Fin g) (Fin g) ℂ) (u v : Fin g → ℤ)
    (z : Fin g → ℂ) :
    theta_phase_2 τ (fun j => (u j : ℂ) / M) (fun j => (v j : ℂ) / M) z =
      exp (2 * Real.pi * I *
        (grid_point M (prime_local_projector M hM u) ⬝ᵥ complex_of_integer_vector (fun j => v j / (M : ℤ)))) *
        the_102 M τ z (prime_local_projector M hM u, prime_local_projector M hM v) := by
  rw [grid_point_add_integer_vector M hM u, grid_point_add_integer_vector M hM v,
    theta_phase_add_integer_left, theta_phase_integer_translation, theta_value_eq_phase]

theorem differentiable_theta_phase (M : ℕ) (hM : 0 < M) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : Siegel_1 τ) (u v : Fin g → ℤ) :
    Differentiable ℂ (theta_phase_2 τ (fun j => (u j : ℂ) / M) (fun j => (v j : ℂ) / M)) := by
  have h : theta_phase_2 τ (fun j => (u j : ℂ) / M) (fun j => (v j : ℂ) / M) = fun z =>
      exp (2 * Real.pi * I *
        (grid_point M (prime_local_projector M hM u) ⬝ᵥ complex_of_integer_vector (fun j => v j / (M : ℤ)))) *
        the_102 M τ z (prime_local_projector M hM u, prime_local_projector M hM v) := by
    ext z; exact grid_point_dot_integer_vector M hM τ u v z
  rw [h]
  exact (ComplexDifferentialRank.differentiable_theta_value hτ.2 _).const_mul _

theorem differentiable_theta_phase_mul_vec (M : ℕ) (hM : 0 < M)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel_1 τ) (u v : Fin g → ℤ)
    (P : Matrix (Fin g) (Fin g) ℂ) :
    Differentiable ℂ fun z =>
      theta_phase_2 τ (fun j => (u j : ℂ) / M) (fun j => (v j : ℂ) / M) (P *ᵥ z) :=
  (differentiable_theta_phase M hM hτ u v).comp (P.mulVecLin.toContinuousLinearMap.differentiable)

end w_arith.AbelianHeights_1
