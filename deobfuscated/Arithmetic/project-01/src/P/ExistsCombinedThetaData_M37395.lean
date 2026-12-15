import P.ResidueMatrixCondition_M90018

set_option autoImplicit false
noncomputable section
namespace TorsionPoints_1.P.residue_set_size
open Matrix Complex ComplexConjugate

variable {g : ℕ}

def exists_combined_theta_data (R : Type) [Ring R] (g : ℕ) : SiegelGeometry.upper_half_plane_relation g R := diagonal (Sum.elim (fun _ => -1) (fun _ => 1))

theorem theta_matrix_mul_self (R : Type) [Ring R] : exists_combined_theta_data R g * exists_combined_theta_data R g = 1 := by
  unfold exists_combined_theta_data; rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext i; cases i <;> simp

theorem theta_matrix_transpose (R : Type) [Ring R] : (exists_combined_theta_data R g)ᵀ = exists_combined_theta_data R g := diagonal_transpose _

theorem map_integral_theta_matrix (R : Type) [Ring R] : local_parameter R (exists_combined_theta_data ℤ g) = exists_combined_theta_data R g := by
  unfold local_parameter exists_combined_theta_data; rw [diagonal_map (by simp)]; congr 1; funext i; cases i <;> simp

theorem theta_matrix_mul_symplectic_form (R : Type) [CommRing R] : exists_combined_theta_data R g * J (Fin g) R * exists_combined_theta_data R g = -J (Fin g) R := by
  unfold exists_combined_theta_data; ext (i | i) (j | j) <;> simp [Matrix.J, diagonal_mul, mul_diagonal]

def image_kernel_factorizations (w : SiegelGeometry.power_series_order_ideal g → ℚ) : SiegelGeometry.power_series_order_ideal g → ℚ := Sum.elim (fun j => -w (.inl j)) (fun j => w (.inr j))

theorem ex_conjugation (z : ℂ) : conj (SiegelGeometry.ex z) = SiegelGeometry.ex (-conj z) := by
  unfold SiegelGeometry.ex; rw [← Complex.exp_conj]; congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]; ring

theorem ex_mul_ex_eq_one_of_add_eq_zero (z : ℂ) : SiegelGeometry.ex (-z) = (SiegelGeometry.ex z)⁻¹ := by
  unfold SiegelGeometry.ex; rw [← Complex.exp_neg]; congr 1; ring

theorem conj_ex_eq_inv {z : ℂ} (h : conj z = z) : conj (SiegelGeometry.ex z) = (SiegelGeometry.ex z)⁻¹ := by
  rw [ex_conjugation, h, ex_mul_ex_eq_one_of_add_eq_zero]

theorem conj_period_expression (τ : SiegelGeometry.WittCoordinateLift g) (w : SiegelGeometry.power_series_order_ideal g → ℚ) : SiegelGeometry.exists_rational_intertwiner_of_weight_vanishing (-(τ.map conj)) (image_kernel_factorizations w) = conj (SiegelGeometry.exists_rational_intertwiner_of_weight_vanishing τ w) := by
  unfold SiegelGeometry.exists_rational_intertwiner_of_weight_vanishing
  rw [Complex.conj_tsum]
  congr 1; funext n
  dsimp only
  rw [ex_conjugation]
  congr 1
  simp only [image_kernel_factorizations, Sum.elim_inl, Sum.elim_inr, dotProduct, mulVec, Matrix.neg_apply, Matrix.map_apply,
    map_sub, map_add, map_div₀, map_sum, map_mul, map_neg, map_intCast, map_ratCast, map_ofNat,
    Rat.cast_neg, neg_mul, mul_neg, Finset.sum_neg_distrib, neg_neg, neg_sub]
  ring

theorem neg_conj_map_re (τ : SiegelGeometry.WittCoordinateLift g) : (-(τ.map conj)).map re = -(τ.map re) := by ext; simp
theorem residue_specialization_restrict (τ : SiegelGeometry.WittCoordinateLift g) : (-(τ.map conj)).map im = τ.map im := by ext; simp

theorem neg_conj_mem_cone {τ : SiegelGeometry.WittCoordinateLift g} (h : τ ∈ SiegelGeometry.exi_130 g) : -(τ.map conj) ∈ SiegelGeometry.exi_130 g := by
  refine ⟨?_, ?_⟩
  · have h1 := h.1
    unfold Matrix.IsSymm at h1 ⊢
    rw [transpose_neg, ← transpose_map, h1]
  · rw [residue_specialization_restrict]; exact h.2

theorem neg_conj_period_matrix_transform (τ : SiegelGeometry.WittCoordinateLift g) : SiegelGeometry.complex_of_rooted_direction_system (-(τ.map conj)) = -(exists_combined_theta_data ℝ g * SiegelGeometry.complex_of_rooted_direction_system τ * exists_combined_theta_data ℝ g) := by
  unfold SiegelGeometry.complex_of_rooted_direction_system; rw [neg_conj_map_re, residue_specialization_restrict]
  unfold exists_combined_theta_data
  ext (i | i) (j | j) <;> simp [diagonal_mul, mul_diagonal]

theorem congruent_intertwiner_mul {N : ℕ} {A B : SiegelGeometry.upper_half_plane_relation g ℤ} (h : SiegelGeometry.congruent_at_prime N A B) (X Y : SiegelGeometry.upper_half_plane_relation g ℤ) :
    SiegelGeometry.congruent_at_prime N (X * A * Y) (X * B * Y) := by
  intro i j
  have e : X * A * Y - X * B * Y = X * (A - B) * Y := by rw [Matrix.mul_sub, Matrix.sub_mul]
  rw [e]
  simp only [mul_apply]
  apply Finset.dvd_sum; intro k _
  apply Dvd.dvd.mul_right
  apply Finset.dvd_sum; intro l _
  exact Dvd.dvd.mul_left (h l k) _

theorem congruent_at_prime_neg {N : ℕ} {A B : SiegelGeometry.upper_half_plane_relation g ℤ} (h : SiegelGeometry.congruent_at_prime N A B) : SiegelGeometry.congruent_at_prime N (-A) (-B) := by
  intro i j
  rw [show -A - -B = -(A - B) by abel, Matrix.neg_apply]
  exact (dvd_neg).mpr (h i j)

theorem rational_characteristic_congr (N : ℕ) (v : SiegelGeometry.power_series_order_ideal g → ℤ) :
    (fun i => (((exists_combined_theta_data ℤ g *ᵥ v) i : ℤ) : ℚ) / (N : ℚ)) = image_kernel_factorizations (fun i => ((v i : ℤ) : ℚ) / (N : ℚ)) := by
  funext i; cases i <;> simp [image_kernel_factorizations, exists_combined_theta_data, mulVec_diagonal, neg_div]

theorem galois_level_neg_conj {σ σ₀ : ℂ ≃+* ℂ} (hc : ∀ z, σ₀ z = conj (σ (conj z))) {τ : SiegelGeometry.WittCoordinateLift g}
    {u : ℕ → SiegelGeometry.upper_half_plane_relation g ℤ} (m : SiegelGeometry.GaloisLevelCompatibility σ₀ τ τ u) :
    SiegelGeometry.GaloisLevelCompatibility σ (-(τ.map conj)) (-(τ.map conj)) (fun N => exists_combined_theta_data ℤ g * u N * exists_combined_theta_data ℤ g) where
  src := neg_conj_mem_cone m.src
  tgt := neg_conj_mem_cone m.src
  cyclotomic_exponents_compatible N N' h0 hd := congruent_intertwiner_mul (m.cyclotomic_exponents_compatible N N' h0 hd) _ _
  mul N hN := by
    have hs : ∀ w, σ w = conj (σ₀ (conj w)) := fun w => by
      rw [hc, Complex.conj_conj, Complex.conj_conj]
    obtain ⟨k, hk, hk'⟩ := m.mul N hN
    refine ⟨k, ?_, ?_⟩
    · rw [hs, conj_ex_eq_inv (by simp), map_inv₀, hk, map_inv₀, conj_ex_eq_inv (by simp), inv_inv]
    · have e1 : (exists_combined_theta_data ℤ g * u N * exists_combined_theta_data ℤ g)ᵀ * J (Fin g) ℤ * (exists_combined_theta_data ℤ g * u N * exists_combined_theta_data ℤ g) =
          -(exists_combined_theta_data ℤ g * ((u N)ᵀ * J (Fin g) ℤ * u N) * exists_combined_theta_data ℤ g) := by
        rw [transpose_mul, transpose_mul, theta_matrix_transpose]
        have e2 : exists_combined_theta_data ℤ g * ((u N)ᵀ * exists_combined_theta_data ℤ g) * J (Fin g) ℤ * (exists_combined_theta_data ℤ g * u N * exists_combined_theta_data ℤ g) =
            exists_combined_theta_data ℤ g * (u N)ᵀ * (exists_combined_theta_data ℤ g * J (Fin g) ℤ * exists_combined_theta_data ℤ g) * u N * exists_combined_theta_data ℤ g := by
          simp only [Matrix.mul_assoc]
        rw [e2, theta_matrix_mul_symplectic_form]
        simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
      have spe_100 : -(exists_combined_theta_data ℤ g * (k • J (Fin g) ℤ) * exists_combined_theta_data ℤ g) = k • J (Fin g) ℤ := by
        rw [Matrix.mul_smul, Matrix.smul_mul, theta_matrix_mul_symplectic_form, smul_neg, neg_neg]
      rw [e1, ← spe_100]
      exact congruent_at_prime_neg (congruent_intertwiner_mul hk' _ _)
  val := by
    obtain ⟨κ, hκ, wed_100⟩ := m.val
    refine ⟨conj κ, by simpa using hκ, fun N N' hN' hd y => ?_⟩
    have hs : ∀ w, σ w = conj (σ₀ (conj w)) := fun w => by
      rw [hc, Complex.conj_conj, Complex.conj_conj]
    have hy : y = exists_combined_theta_data ℤ g *ᵥ (exists_combined_theta_data ℤ g *ᵥ y) := by rw [mulVec_mulVec, theta_matrix_mul_self, one_mulVec]
    have hu : (exists_combined_theta_data ℤ g * u N' * exists_combined_theta_data ℤ g) *ᵥ y = exists_combined_theta_data ℤ g *ᵥ (u N' *ᵥ (exists_combined_theta_data ℤ g *ᵥ y)) := by
      rw [mulVec_mulVec, mulVec_mulVec]
    have l1 : (fun i => ((y i : ℤ) : ℚ) / (N : ℚ)) = image_kernel_factorizations (fun i => (((exists_combined_theta_data ℤ g *ᵥ y) i : ℤ) : ℚ) / (N : ℚ)) := by
      conv_lhs => rw [hy]
      exact rational_characteristic_congr N _
    rw [hu, rational_characteristic_congr, l1, conj_period_expression, hs, Complex.conj_conj, wed_100 N N' hN' hd, map_mul, conj_period_expression]

theorem reduce_matrix_mul_1 {κ ι μ : Type} [Fintype ι] (n : ℕ+) (a : Matrix κ ι TorsionPoints_1.compatible_residues) (b : Matrix ι μ TorsionPoints_1.compatible_residues) :
    TorsionPoints_1.pow_100 n (a * b) = TorsionPoints_1.pow_100 n a * TorsionPoints_1.pow_100 n b := by
  ext i j; simp [TorsionPoints_1.pow_100, mul_apply]

theorem local_parameter_mod {κ ι : Type} (n : ℕ+) (a : Matrix κ ι ℤ) : TorsionPoints_1.pow_100 n (local_parameter TorsionPoints_1.compatible_residues a) = local_parameter (ZMod n) a := by
  ext i j; simp [TorsionPoints_1.pow_100, local_parameter]

end TorsionPoints_1.P.residue_set_size

open Matrix ComplexConjugate TorsionPoints_1.P.residue_set_size in
theorem TorsionPoints_1.P.torsion_points_residue_matrix_property : TorsionPoints_1.residue_matrix_property := by
  intro k ι _ _ L c hc hL
  obtain ⟨h, τ, E, φ, hh, hτ, hE, blo_104, hj, hm⟩ := hL
  refine ⟨h, -(τ.map conj), -E, fun i => φ i * exists_combined_theta_data ℤ h, hh, neg_conj_mem_cone hτ, by rw [transpose_neg, hE], ?_, ?_, ?_⟩
  · have e : ∀ i, (TorsionPoints_1.local_parameter ℚ (φ i * exists_combined_theta_data ℤ h))ᵀ * -E * TorsionPoints_1.local_parameter ℚ (φ i * exists_combined_theta_data ℤ h) =
        -(exists_combined_theta_data ℚ h * ((TorsionPoints_1.local_parameter ℚ (φ i))ᵀ * E * TorsionPoints_1.local_parameter ℚ (φ i)) * exists_combined_theta_data ℚ h) := by
      intro i; rw [TorsionPoints_1.local_parameter_mul, map_integral_theta_matrix, transpose_mul, theta_matrix_transpose]
      simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
    rw [Finset.sum_congr rfl (fun i _ => e i), Finset.sum_neg_distrib, ← Finset.sum_mul, ← Finset.mul_sum, blo_104,
      theta_matrix_mul_symplectic_form, neg_neg]
  · intro i
    dsimp only
    rw [show (L.disjoint_average_norm_dist_bounds c).j = -L.j from rfl]
    rw [TorsionPoints_1.local_parameter_mul, map_integral_theta_matrix, neg_conj_period_matrix_transform, neg_neg]
    have e := hj i
    calc TorsionPoints_1.local_parameter ℝ (φ i) * exists_combined_theta_data ℝ h * (exists_combined_theta_data ℝ h * SiegelGeometry.complex_of_rooted_direction_system τ * exists_combined_theta_data ℝ h)
        = -(TorsionPoints_1.local_parameter ℝ (φ i) * -SiegelGeometry.complex_of_rooted_direction_system τ) * exists_combined_theta_data ℝ h := by
          rw [Matrix.mul_neg, neg_neg]
          simp only [← Matrix.mul_assoc]
          rw [Matrix.mul_assoc (TorsionPoints_1.local_parameter ℝ (φ i)) (exists_combined_theta_data ℝ h) (exists_combined_theta_data ℝ h), theta_matrix_mul_self, Matrix.mul_one]
      _ = -L.j * (TorsionPoints_1.local_parameter ℝ (φ i) * exists_combined_theta_data ℝ h) := by
          rw [e]; simp only [Matrix.neg_mul, Matrix.mul_assoc]
  · intro σ
    obtain ⟨u, ⟨u', uniform_intermediate_valuation_condition_1, hrd⟩, hu⟩ := hm (c σ)
    refine ⟨TorsionPoints_1.local_parameter TorsionPoints_1.compatible_residues (exists_combined_theta_data ℤ h) * u * TorsionPoints_1.local_parameter TorsionPoints_1.compatible_residues (exists_combined_theta_data ℤ h), ⟨fun N => exists_combined_theta_data ℤ h * u' N * exists_combined_theta_data ℤ h, galois_level_neg_conj (hc σ) uniform_intermediate_valuation_condition_1, ?_⟩, ?_⟩
    · intro N
      rw [reduce_matrix_mul_1, reduce_matrix_mul_1, local_parameter_mod, hrd N]
      dsimp only
      rw [TorsionPoints_1.local_parameter_mul, TorsionPoints_1.local_parameter_mul]
    · intro i
      dsimp only
      rw [show (L.disjoint_average_norm_dist_bounds c).ρ σ = L.ρ (c σ) from rfl]
      rw [TorsionPoints_1.local_parameter_mul, map_integral_theta_matrix]
      simp only [← Matrix.mul_assoc]
      rw [Matrix.mul_assoc (TorsionPoints_1.local_parameter TorsionPoints_1.compatible_residues (φ i)) (exists_combined_theta_data TorsionPoints_1.compatible_residues h) (exists_combined_theta_data TorsionPoints_1.compatible_residues h), theta_matrix_mul_self, Matrix.mul_one, hu i]
