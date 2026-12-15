import Mathlib.NumberTheory.SumFourSquares
import P.ExistsBilinearLift_M08110

section
open ExplicitBounds_1.torsion_conjecture ExplicitBounds_1.ArithmeticLinearAlgebra
open Matrix Module
noncomputable section
namespace ExplicitBounds_1.AbelianVariety_1.dedekind_domain_field_condition_2

variable {K M : padic_galois_group} {A B C : ProperIntegralVariety K} {e : rational_alg_closure →+* ℂ} {ε : ℚ →
    rational_alg_closure} {g : ℕ} {π : matrix_parameter_space (Fin g) →+ weierstrass_representation_space A}
variable {n : Type} [Fintype n] [DecidableEq n]

abbrev matrix_index_space_1 (n : Type) : Type := Σ _ : Fin 8, n

def matrix_subgroup_condition_2 (L : AddSubgroup (matrix_parameter_space n)) (a : matrix_parameter_space n) : Prop :=
  ∀ b ∈ L, ∃ z : ℤ, matrix_parameter_pairing a b = z

structure SymplecticLatticeComparison (L : AddSubgroup (matrix_parameter_space n))
    (T : matrix_parameter_space (matrix_index_space_1 n) ≃ₗ[ℚ] matrix_parameter_space (matrix_index_space_1 n)) (l : ℕ) : Prop where
  sp : ∀ a b, matrix_parameter_pairing (T a) (T b) = matrix_parameter_pairing a b
  ne : l ≠ 0
  low : ∀ a, (∀ i, sigma_block_projection i (T a) ∈ L) → a ∈ prime_matrix_lattice _
  up : ∀ a ∈ prime_matrix_lattice _, ∀ i, l • sigma_block_projection i (T a) ∈ L
  keep : ∀ y : matrix_parameter_space n →ₗ[ℚ] matrix_parameter_space n, (∀ a ∈ L, y a ∈ L) →
    (∀ a, matrix_subgroup_condition_2 L a → matrix_subgroup_condition_2 L (y a)) →
    ∀ a ∈ prime_matrix_lattice _, T.symm (block_diagonal_linear_map (fun _ : Fin 8 => y) (T a)) ∈ prime_matrix_lattice _

def rational_entry_subgroup : AddSubgroup ℚ where
  carrier := {x | ∃ z : ℤ, x = z}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := fun ⟨a, p⟩ ⟨b, q⟩ => ⟨a + b, by rw [p, q, Int.cast_add]⟩
  neg_mem' := fun ⟨a, p⟩ => ⟨-a, by rw [p, Int.cast_neg]⟩

def period_subgroup_transform (L : AddSubgroup (matrix_parameter_space n)) : AddSubgroup (matrix_parameter_space n) where
  carrier := {a | ∀ b ∈ L, matrix_bilinear_form n a b ∈ rational_entry_subgroup}
  zero_mem' := fun _ _ => by rw [map_zero]; exact zero_mem _
  add_mem' := fun p q b m => by rw [map_add]; exact add_mem (p b m) (q b m)
  neg_mem' := fun p b m => by rw [map_neg]; exact neg_mem (p b m)

def four_tuple_matrix_action (A : Matrix (Fin 4) (Fin 4) ℤ) :
    (Fin 4 → matrix_parameter_space n) →ₗ[ℚ] Fin 4 → matrix_parameter_space n :=
  LinearMap.pi fun i => ∑ j, A i j • LinearMap.proj j

def fourfold_matrix_pairing : (Fin 4 → matrix_parameter_space n) →ₗ[ℚ] (Fin 4 → matrix_parameter_space n) →ₗ[ℚ] ℚ :=
  ∑ i, (matrix_bilinear_form n).compl₁₂ (LinearMap.proj i) (LinearMap.proj i)

section
variable {G G' : AddSubgroup (matrix_parameter_space n)} {u v : Fin 4 → matrix_parameter_space n}

theorem four_tuple_matrix_action_apply (A : Matrix (Fin 4) (Fin 4) ℤ) (u : Fin 4 → matrix_parameter_space n) (i) :
    four_tuple_matrix_action A u i = ∑ j, A i j • u j := by
  simp [four_tuple_matrix_action]

theorem pairing_eq_sum (u v : Fin 4 → matrix_parameter_space n) :
    fourfold_matrix_pairing u v = ∑ i, matrix_bilinear_form n (u i) (v i) := by
  simp [fourfold_matrix_pairing]

theorem period_pairing_skew (u v : Fin 4 → matrix_parameter_space n) :
    fourfold_matrix_pairing u v = -fourfold_matrix_pairing v u := by
  rw [pairing_eq_sum, pairing_eq_sum, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => matrix_pairing_skew_1 _ _

theorem pairing_action_transpose (A : Matrix (Fin 4) (Fin 4) ℤ) (u v : Fin 4 →
    matrix_parameter_space n) :
    fourfold_matrix_pairing u (four_tuple_matrix_action A v) = fourfold_matrix_pairing (four_tuple_matrix_action Aᵀ u) v := by
  simp only [pairing_eq_sum, four_tuple_matrix_action_apply, map_sum, map_zsmul, LinearMap.sum_apply,
    LinearMap.smul_apply,
    transpose_apply]
  exact Finset.sum_comm

theorem four_tuple_action_comp {A A' : Matrix (Fin 4) (Fin 4) ℤ} {s : ℤ}
    (h : A * A' = s • 1)
    (u : Fin 4 → matrix_parameter_space n) : four_tuple_matrix_action A (four_tuple_matrix_action A' u) = s • u := by
  funext i
  have : ∀ k, ∑ j, A i j * A' j k = if i = k then s else 0 := fun k => by
    simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun h i) k
  simp only [four_tuple_matrix_action_apply, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, this]
  simp

theorem four_tuple_action_mem (A : Matrix (Fin 4) (Fin 4) ℤ) (h : ∀ i, u i ∈ G) (i) :
    four_tuple_matrix_action A u i ∈ G :=
  four_tuple_matrix_action_apply A u i ▸ sum_mem fun j _ => zsmul_mem (h j) _

theorem pairing_mem_of_mem_period_transform (h : ∀ i, u i ∈ period_subgroup_transform G) (h' : ∀ i, v i ∈ G) :
    fourfold_matrix_pairing u v ∈ rational_entry_subgroup :=
  pairing_eq_sum u v ▸ sum_mem fun i _ => h i _ (h' i)

theorem period_pairing_mem (h : ∀ i, u i ∈ G) (h' : ∀ i, v i ∈ period_subgroup_transform G) :
    fourfold_matrix_pairing u v ∈ rational_entry_subgroup :=
  period_pairing_skew u v ▸ neg_mem (pairing_mem_of_mem_period_transform h' h)

theorem mem_period_transform_of_pairing (h : ∀ v : Fin 4 → matrix_parameter_space n, (∀ i, v i ∈ G) →
    fourfold_matrix_pairing u v ∈ rational_entry_subgroup) (i) : u i ∈ period_subgroup_transform G :=
  fun b m => by
    have := h (Pi.single i b) fun j => by
      rw [Pi.single_apply]
      split_ifs
      exacts [m, zero_mem _]
    rwa [pairing_eq_sum, Finset.sum_eq_single i (fun j _ c => by
      rw [Pi.single_eq_of_ne c, map_zero])
      (by simp), Pi.single_eq_same] at this

theorem nsmul_mem_prime_lattice_1 {m : ℕ} (k : ∀ a ∈ prime_matrix_lattice n,
    m • a ∈ G) {a : matrix_parameter_space n} (h : a ∈ period_subgroup_transform G) : m • a ∈ prime_matrix_lattice n :=
  mem_prime_lattice_of_integral_pairing fun b q => by
    have := h _ (k b q)
    rw [map_nsmul] at this
    rw [matrix_pairing_eq, map_nsmul]
    exact this

theorem period_transform_transform_subset (h : G ≤ prime_matrix_lattice n) {m : ℕ} (m0 : m ≠ 0)
    (k : ∀ a ∈ prime_matrix_lattice n, m • a ∈ G) {x : matrix_parameter_space n}
    (q : x ∈ period_subgroup_transform (period_subgroup_transform G)) : x ∈ G := by
  have c : ∀ y : matrix_parameter_space n, m • (m : ℚ)⁻¹ • y = y := fun y => by
    rw [← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ (Nat.cast_ne_zero.2 m0)]
  have := matrix_pairing_integrality_duality m0 (Q := G.comap (nsmulAddMonoidHom m)) k
    (x := (m : ℚ)⁻¹ • x)
    (by
      rw [c]
      exact mem_prime_lattice_of_integral_pairing fun b p => q b fun a r =>
        lattice_pairing_integral p (h r)) fun b _ r => by
      have := q ((m : ℚ)⁻¹ • b) fun a p => by
        have := r ((m : ℚ)⁻¹ • a) (by change m • _ ∈ G; rwa [c]) (by rw [c]; exact h p)
        rw [matrix_pairing_eq, map_smul] at this
        rw [map_smul]
        exact this
      rw [map_smul] at this
      rw [matrix_pairing_eq, map_smul]
      exact this
  exact c x ▸ this

theorem lattice_membership_of_four_square_similitude (h : G ≤ prime_matrix_lattice n) {m : ℕ} (m0 : m ≠ 0)
    (k : ∀ a ∈ prime_matrix_lattice n, m • a ∈ G)
    {A : Matrix (Fin 4) (Fin 4) ℤ} {s : ℤ} (a₁ : A * Aᵀ = s • 1) (a₂ : Aᵀ * A = s • 1)
    (e : s + 1 = m * m) (u v : Fin 4 → matrix_parameter_space n) :
    ((∀ i, u i ∈ period_subgroup_transform G) ∧ ∀ i, (v - four_tuple_matrix_action A u) i ∈ G) ↔ ∀ u' v' : Fin 4 →
      matrix_parameter_space n,
      (∀ i, u' i ∈ period_subgroup_transform G) → (∀ i, (v' - four_tuple_matrix_action A u') i ∈ G) →
        fourfold_matrix_pairing u u' + fourfold_matrix_pairing v v' ∈ rational_entry_subgroup := by
  have le : G ≤ period_subgroup_transform G :=
    fun a p b q => lattice_pairing_integral (h p) (h q)
  have iso : ∀ u v : Fin 4 → matrix_parameter_space n, (∀ i, u i ∈ period_subgroup_transform G) →
    (∀ i, (v - four_tuple_matrix_action A u) i ∈ G) →
      ∀ u' v' : Fin 4 → matrix_parameter_space n, (∀ i, u' i ∈ period_subgroup_transform G) →
        (∀ i, (v' - four_tuple_matrix_action A u') i ∈ G) →
        fourfold_matrix_pairing u u' + fourfold_matrix_pairing v v' ∈ rational_entry_subgroup := fun u v p q u' v' p' q' => by
    obtain ⟨w, rfl⟩ : ∃ w, v = four_tuple_matrix_action A u + w := ⟨v - four_tuple_matrix_action A u, by abel⟩
    obtain ⟨w', rfl⟩ : ∃ w', v' = four_tuple_matrix_action A u' + w' := ⟨v' - four_tuple_matrix_action A u', by abel⟩
    rw [add_sub_cancel_left] at q q'
    have b₁ : fourfold_matrix_pairing (m • u) (m • u') ∈ rational_entry_subgroup :=
      pairing_eq_sum (m • u) (m • u') ▸ sum_mem fun i _ =>
        lattice_pairing_integral (nsmul_mem_prime_lattice_1 k
          (p i)) (nsmul_mem_prime_lattice_1 k (p' i))
    have b₂ := pairing_mem_of_mem_period_transform (four_tuple_action_mem A p) q'
    have b₃ := period_pairing_mem q (four_tuple_action_mem A p')
    have b₄ := pairing_mem_of_mem_period_transform (fun i => le (q i)) q'
    have h_loc_19190 : fourfold_matrix_pairing (four_tuple_matrix_action A u) (four_tuple_matrix_action A u') = s * fourfold_matrix_pairing u
      u' := by
      rw [pairing_action_transpose, four_tuple_action_comp a₂, map_zsmul,
        LinearMap.smul_apply, zsmul_eq_mul]
    have e' : (s : ℚ) + 1 = m * m := by exact_mod_cast e
    convert add_mem (add_mem b₁ b₂) (add_mem b₃ b₄) using 1
    simp only [map_add, LinearMap.add_apply, map_nsmul, LinearMap.smul_apply, h_loc_19190]
    simp only [nsmul_eq_mul]
    linear_combination fourfold_matrix_pairing u u' * e'
  refine ⟨fun p u' v' => iso u v p.1 p.2 u' v', fun p => ?_⟩
  have pu := mem_period_transform_of_pairing (u := u) (G := G) fun x q => by
    simpa using p x 0 (fun i => le (q i)) fun i => by
      rw [zero_sub]
      exact neg_mem (four_tuple_action_mem A q i)
  have complex_coordinate_components := mem_period_transform_of_pairing (u := v) (G := G) fun x q => by
    simpa using p 0 x (fun i => zero_mem _) (by simpa using q)
  refine ⟨pu, fun i => ?_⟩
  have exists_uniform_valuation_bound_of_is_algebraic : ∀ i, (v - four_tuple_matrix_action A u) i ∈ period_subgroup_transform G :=
    fun i => sub_mem (complex_coordinate_components i) (four_tuple_action_mem A pu i)
  have pt := mem_period_transform_of_pairing (u := four_tuple_matrix_action Aᵀ (v - four_tuple_matrix_action A u))
    (G := period_subgroup_transform G) fun x q => by
    have z : ∀ y : Fin 4 → matrix_parameter_space n, ∀ i, (four_tuple_matrix_action A y - four_tuple_matrix_action A y) i ∈ G :=
      fun y i => by
      rw [sub_self]
      exact zero_mem _
    have := sub_mem (p x _ q (z x)) (iso u _ pu (z u) x _ q (z x))
    rwa [add_sub_add_left_eq_sub, ← LinearMap.sub_apply, ← map_sub,
      pairing_action_transpose] at this
  have := four_tuple_action_mem A (fun i => period_transform_transform_subset h m0 k (pt i)) i
  rw [four_tuple_action_comp a₁] at this
  have := sub_mem (k _ (nsmul_mem_prime_lattice_1 k (exists_uniform_valuation_bound_of_is_algebraic i))) this
  rwa [Pi.smul_apply, ← mul_smul, ← natCast_zsmul, ← sub_smul, Nat.cast_mul, ← e,
    add_sub_cancel_left,
    one_smul] at this

theorem exists_four_square_similitude {m : ℕ} (m0 : m ≠ 0) :
    ∃ (A : Matrix (Fin 4) (Fin 4) ℤ) (s : ℤ),
    A * Aᵀ = s • 1 ∧ Aᵀ * A = s • 1 ∧ s + 1 = m * m := by
  obtain ⟨a, b, c, d, e⟩ := Nat.sum_four_squares (m * m - 1)
  have := Nat.mul_pos (Nat.pos_of_ne_zero m0) (Nat.pos_of_ne_zero m0)
  refine ⟨!![a, -b, -c, -d; b, a, -d, c; c, d, a, -b; d, -c, b, a],
    a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2, ?_, ?_, by exact_mod_cast (by omega)⟩
  all_goals
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

end

end ExplicitBounds_1.AbelianVariety_1.dedekind_domain_field_condition_2

end

end

section
open ExplicitBounds_1.torsion_conjecture ExplicitBounds_1.ArithmeticLinearAlgebra
open Matrix Module
noncomputable section
namespace ExplicitBounds_1.AbelianVariety_1.dedekind_domain_field_condition_2

variable {K M : padic_galois_group} {A B C : ProperIntegralVariety K} {e : rational_alg_closure →+* ℂ} {ε : ℚ →
    rational_alg_closure} {g : ℕ} {X : AlgebraicThetaData M e ε (Fin g)}
  {π : matrix_parameter_space (Fin g) →+ weierstrass_representation_space A}
variable {T : matrix_parameter_space (matrix_index_space_1 (Fin g)) ≃ₗ[ℚ] matrix_parameter_space (matrix_index_space_1 (Fin g))} {l : ℕ}

theorem SymplecticLatticeComparison.exists_linear_lift_on_torsion (h : TorsionUniformization A X π)
    (z : SymplecticLatticeComparison π.ker T l) {γ : number_field_extension_data_1 K} (f : extension_data_condition A ε γ) :
    ∃ c : ℕ, c ≠ 0 ∧ ∀ (N : ℕ) (U : matrix_parameter_space (Fin g) →ₗ[ℚ] matrix_parameter_space (Fin g)), c ∣ N →
      (∀ a, π (N • a) = 0 → γ • π a = π (U a) ∧
        ∀ b, π (N • b) = 0 → γ.1 (ε (matrix_parameter_pairing a b)) = ε (matrix_parameter_pairing (U a) (U b))) →
      ∀ a, 8 • a ∈ prime_matrix_lattice _ →
        T.symm (block_diagonal_linear_map (fun _ : Fin 8 => U) (T a)) - a ∈ prime_matrix_lattice _ := by
  obtain ⟨k₁, m, m0, k₂⟩ := h.ker
  have t := X.measure_estimate_of_continuous_graph.affine_map_intertwines 2 le_rfl
  obtain ⟨c, hc⟩ : ∃ c, c = m * (m * 8) := ⟨_, rfl⟩
  have c0 : c ≠ 0 := by rw [hc]; positivity
  refine ⟨c, c0, fun N U ⟨d, hd⟩ u a ha => ?_⟩
  have lv : ∀ {j : ℕ} {a}, j ∣ c → π (j • a) = 0 → π (N • a) = 0 := fun ⟨i, p⟩ q => by
    rw [hd, p, mul_assoc, mul_comm, mul_smul, map_nsmul, q, smul_zero]
  have l1 : ∀ {a}, π a = 0 → π (N • a) = 0 := fun q => by rw [map_nsmul, q, smul_zero]
  have u1 : ∀ {a}, π a = 0 → π (U a) = 0 := fun q => by rw [← (u _ (l1 q)).1, q, smul_zero]
  have h_loc_9025 : ∀ a, π (8 • a) = 0 → π (U a - a) = 0 := fun a q => by
    rw [map_sub, ← (u _ (lv ⟨m * m, by rw [hc]; ring⟩ q)).1, f.1 _ (map_nsmul π 8 a ▸ q), sub_self]
  obtain ⟨y, hy⟩ : ∃ y : matrix_parameter_space (Fin g) →ₗ[ℚ] matrix_parameter_space (Fin g), ∀ a, y (8 • a) = U a - a :=
    ⟨(8 : ℚ)⁻¹ • (U - LinearMap.id), fun a => by
      rw [map_nsmul, LinearMap.smul_apply, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul]
      norm_num⟩
  convert z.keep y (fun x q => ?_) (fun x q b hb => ?_) _ ha using 1
  · refine T.injective (eq_of_sigma_block_projections_eq fun i => ?_)
    rw [map_sub, T.apply_symm_apply, T.apply_symm_apply, map_sub, sigma_block_projection_map,
      sigma_block_projection_map, map_nsmul T,
      map_nsmul (sigma_block_projection i), hy]
  · obtain ⟨x, rfl⟩ := exists_smul_eq_1 (m := 8) (by decide) x
    exact hy x ▸ h_loc_9025 x q
  obtain ⟨x, rfl⟩ := exists_smul_eq_1 (m := 8) (by decide) x
  have x1 : π (c • x) = 0 := by
    rw [hc, mul_smul, mul_smul]
    exact k₂ _ (mem_prime_lattice_of_integral_pairing fun w p => by
      simpa only [matrix_pairing_eq, map_nsmul, LinearMap.smul_apply,
        smul_comm m 8] using q _ (k₂ w p))
  obtain ⟨b, rfl⟩ := exists_smul_eq_1 c0 b
  have evr_100 : c • γ⁻¹ • π b = 0 := by rw [← smul_comm, ← map_nsmul, hb, smul_zero]
  obtain ⟨s, hs⟩ := h.exists_theta_mem_mul_with_smul_identity _ (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨c, Nat.pos_of_ne_zero c0, evr_100⟩)
  rw [← hs, ← map_nsmul] at evr_100
  have tez_100 : π (b - U s) = 0 := by
    rw [map_sub, ← (u _ (lv dvd_rfl evr_100)).1, hs, smul_inv_smul, sub_self]
  obtain ⟨v, wed_100⟩ := exists_smul_eq_1 (m := 8) (by decide) (c • s)
  obtain ⟨z₁, e₁⟩ := lattice_pairing_integral_1 (k₁ (u1 x1)) (k₁ tez_100)
  obtain ⟨z₂, e₂⟩ := lattice_pairing_integral_1 (k₁ x1) (k₁ tez_100)
  obtain ⟨z₃, e₃⟩ := q _ (h_loc_9025 v (wed_100 ▸ evr_100))
  obtain ⟨h_le_817, e₄⟩ := q _ evr_100
  have e₅ := (u x (lv dvd_rfl x1)).2 _ (l1 evr_100)
  have e₆ : matrix_parameter_pairing x (c • s) = h_le_817 * (1 / 8) := by
    rw [← e₄, matrix_pairing_eq (8 • x), map_nsmul (matrix_bilinear_form _), LinearMap.smul_apply,
      nsmul_eq_mul, matrix_pairing_eq]
    ring
  rw [e₆, (theta_character_zsmul t _ _).1, map_zpow₀, f.2, ← (theta_character_zsmul t _ _).1,
    ← e₆] at e₅
  have e₇ : ε (matrix_parameter_pairing (U x) (U (c • s)) - matrix_parameter_pairing x (c • s)) = 1 :=
    mul_right_cancel₀ (theta_character_zsmul t 0 _).2
    (by rw [← t.add, sub_add_cancel, one_mul, e₅])
  obtain ⟨h_le_1374, e₈⟩ := (phase_double_eq_one_iff_integer _).1 ((X.dyadic_quadratic_valuation_bound.ex _).symm.trans (by
    rw [two_mul, t.add, e₇, one_mul, map_one]))
  have h_loc_11120 := congrArg (fun w => matrix_parameter_pairing x (U w - w)) wed_100
  refine ⟨z₁ - z₂ - z₃ + h_le_1374, ?_⟩
  simp only [hy]
  simp only [matrix_pairing_eq, map_sub, map_nsmul, LinearMap.sub_apply,
    LinearMap.smul_apply] at e₁ e₂ e₃ e₈ h_loc_11120 ⊢
  simp only [nsmul_eq_mul] at e₁ e₂ e₃ e₈ h_loc_11120 ⊢
  push_cast at *
  linear_combination e₁ - e₂ - e₃ + e₈ - h_loc_11120

end ExplicitBounds_1.AbelianVariety_1.dedekind_domain_field_condition_2

end

end
