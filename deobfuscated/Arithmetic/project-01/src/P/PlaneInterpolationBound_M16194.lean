module
public import P.UniformModelCondition_M38986
public import P.RealMatrixCondition_M11308
public import P.FiniteFourierIdentity_M25033
public import P.SummableNormThetaDerivative_M50379

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Matrix MvPolynomial Complex

variable {g : ℕ}

private def fourier_character (N : ℕ) (m : Fin g → ℤ) (z : Fin g → ℂ) : ℂ :=
  exp (2 * Real.pi * I * (∑ j, (m j : ℂ) * z j) / N)

private def has_fourier_expansion_2 (N : ℕ) (f : (Fin g → ℂ) → ℂ) (a : (Fin g → ℤ) → ℂ) : Prop :=
  ∀ z, Summable (fun m => ‖a m * fourier_character N m z‖) ∧
    HasSum (fun m => a m * fourier_character N m z) (f z)

private lemma fourier_character_add_1 (N : ℕ) (m m' : Fin g → ℤ) (z : Fin g → ℂ) :
    fourier_character N (m + m') z = fourier_character N m z * fourier_character N m' z := by
  rw [fourier_character, fourier_character, fourier_character, ← exp_add]
  congr 1
  simp only [Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib]
  ring

private lemma fourier_character_add_2 (N : ℕ) (m : Fin g → ℤ) (z w : Fin g → ℂ) :
    fourier_character N m (z + w) = fourier_character N m z * fourier_character N m w := by
  rw [fourier_character, fourier_character, fourier_character, ← exp_add]
  congr 1
  simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  ring

private lemma fourier_character_zero_2 (N : ℕ) (z : Fin g → ℂ) : fourier_character N 0 z = 1 := by
  simp [fourier_character]

private lemma fourier_character_zero (N : ℕ) (m : Fin g → ℤ) : fourier_character N m 0 = 1 := by
  simp [fourier_character]

private lemma fourier_character_neg_mul (N : ℕ) (s : Fin g → ℤ) (z : Fin g → ℂ) :
    fourier_character N (-s) z * fourier_character N s z = 1 := by
  rw [← fourier_character_add_1, neg_add_cancel, fourier_character_zero_2]

private lemma has_fourier_expansion_2.plane_interpolation_bound {N : ℕ} (hN : N ≠ 0) {f : (Fin g → ℂ) → ℂ}
    {a b : (Fin g → ℤ) → ℂ} (ha : has_fourier_expansion_2 N f a) (hb : has_fourier_expansion_2 N f b) : a = b := by
  have hsum : Summable fun m => ‖(a - b) m‖ := by
    refine ((ha 0).1.add (hb 0).1).of_nonneg_of_le (fun _ => norm_nonneg _) fun m => ?_
    simp only [fourier_character_zero, mul_one, Pi.sub_apply]
    exact norm_sub_le _ _
  have h_mem_816 : ∀ t : Fin g → ℝ, HasSum (fun m => (a - b) m *
      exp (2 * Real.pi * I * ((∑ i, (m i : ℝ) * t i : ℝ) : ℂ))) 0 := by
    intro t
    have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
    have hz : ∀ m, fourier_character N m (fun j => (N : ℂ) * t j) =
        exp (2 * Real.pi * I * ((∑ i, (m i : ℝ) * t i : ℝ) : ℂ)) := by
      intro m
      rw [fourier_character]
      congr 1
      push_cast
      rw [mul_div_assoc, Finset.sum_div]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      field_simp
    have h := (ha fun j => (N : ℂ) * t j).2.sub (hb fun j => (N : ℂ) * t j).2
    rw [sub_self] at h
    convert h using 1
    funext m
    rw [Pi.sub_apply, hz, sub_mul]
  exact sub_eq_zero.mp (finite_fourier_identity (Fin g) (a - b) hsum h_mem_816)

private lemma has_fourier_expansion_unit (N : ℕ) : has_fourier_expansion_2 N (g := g) (fun _ => 0) 0 := by
  intro z
  simp only [Pi.zero_apply, zero_mul, norm_zero]
  exact ⟨summable_zero, hasSum_zero⟩

private lemma fourier_expansion_one_2 (N : ℕ) :
    has_fourier_expansion_2 N (g := g) (fun _ => 1) (Pi.single 0 1) := by
  intro z
  have h0 : ∀ m, m ≠ 0 → (Pi.single 0 1 : (Fin g → ℤ) → ℂ) m * fourier_character N m z = 0 :=
    fun m hm => by simp [hm]
  refine ⟨(hasSum_single (0 : Fin g → ℤ) fun m hm => by rw [h0 m hm, norm_zero]).summable, ?_⟩
  convert hasSum_single (0 : Fin g → ℤ) h0 using 1
  simp [fourier_character_zero_2]

private lemma has_fourier_expansion_2.add {N : ℕ} {f h : (Fin g → ℂ) → ℂ} {a b : (Fin g → ℤ) → ℂ}
    (ha : has_fourier_expansion_2 N f a) (hb : has_fourier_expansion_2 N h b) :
    has_fourier_expansion_2 N (fun z => f z + h z) (a + b) := by
  intro z
  refine ⟨((ha z).1.add (hb z).1).of_nonneg_of_le (fun _ => norm_nonneg _) fun m => ?_, ?_⟩
  · rw [Pi.add_apply, add_mul]
    exact norm_add_le _ _
  · convert (ha z).2.add (hb z).2 using 1
    funext m
    rw [Pi.add_apply, add_mul]

private lemma has_fourier_expansion_2.expansion_const_mul {N : ℕ} {f : (Fin g → ℂ) → ℂ} {a : (Fin g → ℤ) → ℂ}
    (ha : has_fourier_expansion_2 N f a) (c : ℂ) : has_fourier_expansion_2 N (fun z => c * f z) (c • a) := by
  intro z
  refine ⟨((ha z).1.mul_left ‖c‖).congr fun m => ?_, ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul, norm_mul, mul_assoc]
  · convert (ha z).2.mul_left c using 1
    funext m
    rw [Pi.smul_apply, smul_eq_mul, mul_assoc]

private lemma has_fourier_expansion_2.mul {N : ℕ} {f h : (Fin g → ℂ) → ℂ} {a b : (Fin g → ℤ) → ℂ}
    (ha : has_fourier_expansion_2 N f a) (hb : has_fourier_expansion_2 N h b) :
    has_fourier_expansion_2 N (fun z => f z * h z) (fun m => ∑' p, a p * b (m - p)) := by
  intro z
  set u : (Fin g → ℤ) → ℂ := fun p => a p * fourier_character N p z
  set v : (Fin g → ℤ) → ℂ := fun q => b q * fourier_character N q z
  have hu : Summable fun p => ‖u p‖ := (ha z).1
  have wed_100 : Summable fun q => ‖v q‖ := (hb z).1
  let e : (Fin g → ℤ) × (Fin g → ℤ) ≃ (Fin g → ℤ) × (Fin g → ℤ) :=
    { toFun := fun x => (x.2, x.1 - x.2)
      invFun := fun y => (y.1 + y.2, y.1)
      left_inv := fun x => by simp
      right_inv := fun y => by simp }
  set F : (Fin g → ℤ) × (Fin g → ℤ) → ℂ := fun x => u x.2 * v (x.1 - x.2)
  have h_monic_44 : F = (fun y : (Fin g → ℤ) × (Fin g → ℤ) => u y.1 * v y.2) ∘ e := rfl
  have hFn : Summable fun x => ‖F x‖ := by
    have := (e.summable_iff (f := fun y : (Fin g → ℤ) × (Fin g → ℤ) => ‖u y.1 * v y.2‖)).mpr
      (Summable.mul_norm hu wed_100)
    exact this
  have hG : HasSum (fun y : (Fin g → ℤ) × (Fin g → ℤ) => u y.1 * v y.2) (f z * h z) := by
    rw [← (ha z).2.tsum_eq, ← (hb z).2.tsum_eq, tsum_mul_tsum_of_summable_norm hu wed_100]
    exact (summable_mul_of_summable_norm hu wed_100).hasSum
  have hF : HasSum F (f z * h z) := by
    rw [h_monic_44]
    exact (e.hasSum_iff).mpr hG
  have h_loc_5629 : ∀ m, (∑' p, a p * b (m - p)) * fourier_character N m z = ∑' p, F (m, p) := by
    intro m
    rw [← tsum_mul_right]
    congr 1
    funext p
    have hm : fourier_character N m z = fourier_character N p z * fourier_character N (m - p) z := by
      rw [← fourier_character_add_1, add_sub_cancel]
    simp only [F, u, v, hm]
    ring
  refine ⟨?_, hF.prod_fiberwise fun m => ?_⟩
  · refine hFn.prod.of_nonneg_of_le (fun _ => norm_nonneg _) fun m => ?_
    rw [h_loc_5629]
    exact norm_tsum_le_tsum_norm (hFn.prod_factor m)
  · rw [h_loc_5629]
    exact (hFn.of_norm.prod_factor m).hasSum

private lemma has_fourier_expansion_finset_sum {N : ℕ} {ι : Type*} (s : Finset ι)
    (F : ι → (Fin g → ℂ) → ℂ) (hF : ∀ i ∈ s, ∃ a, has_fourier_expansion_2 N (F i) a) :
    ∃ a, has_fourier_expansion_2 N (fun z => ∑ i ∈ s, F i z) a := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simpa using has_fourier_expansion_unit N⟩
  | @insert i s hi ih =>
    obtain ⟨a, ha⟩ := hF i (Finset.mem_insert_self i s)
    obtain ⟨b, hb⟩ := ih fun j hj => hF j (Finset.mem_insert_of_mem hj)
    refine ⟨a + b, ?_⟩
    simpa only [Finset.sum_insert hi] using ha.add hb

private lemma has_fourier_expansion_finset_prod {N : ℕ} {ι : Type*} (s : Finset ι)
    (F : ι → (Fin g → ℂ) → ℂ) (hF : ∀ i ∈ s, ∃ a, has_fourier_expansion_2 N (F i) a) :
    ∃ a, has_fourier_expansion_2 N (fun z => ∏ i ∈ s, F i z) a := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨_, by simpa using fourier_expansion_one_2 N⟩
  | @insert i s hi ih =>
    obtain ⟨a, ha⟩ := hF i (Finset.mem_insert_self i s)
    obtain ⟨b, hb⟩ := ih fun j hj => hF j (Finset.mem_insert_of_mem hj)
    exact ⟨_, by simpa only [Finset.prod_insert hi] using ha.mul hb⟩

private lemma has_fourier_expansion_pow {N : ℕ} {f : (Fin g → ℂ) → ℂ}
    (hf : ∃ a, has_fourier_expansion_2 N f a) (n : ℕ) : ∃ a, has_fourier_expansion_2 N (fun z => f z ^ n) a := by
  induction n with
  | zero => exact ⟨_, by simpa using fourier_expansion_one_2 N⟩
  | succ n ih =>
    obtain ⟨a, ha⟩ := ih
    obtain ⟨b, hb⟩ := hf
    exact ⟨_, by simpa only [pow_succ] using ha.mul hb⟩

private lemma has_fourier_expansion_theta {N : ℕ} (hN : N ≠ 0)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : Siegel_1 τ) (c : Der_100 g N) :
    ∃ a, has_fourier_expansion_2 N (fun z => the_102 N τ z c) a := by
  classical
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  set ι : (Fin g → ℤ) → (Fin g → ℤ) := fun n j => (N : ℤ) * n j + ((c.1 j : ℕ) : ℤ) with hι
  have hinj : Function.Injective ι := by
    intro n n' h
    funext j
    have h1 := congrFun h j
    simp only [ι, add_left_inj] at h1
    exact mul_left_cancel₀ (Int.natCast_ne_zero.mpr hN) h1
  set u : (Fin g → ℤ) → Fin g → ℂ := fun n j => (n j : ℂ) + ((c.1 j : ℕ) : ℂ) / N with hu
  set t : (Fin g → ℤ) → ℂ := fun n => exp (Real.pi * I * (u n ⬝ᵥ τ *ᵥ u n) +
    2 * Real.pi * I * (u n ⬝ᵥ fun j => ((c.2 j : ℕ) : ℂ) / N)) with ht
  have h_loc_5629 : ∀ z n, t n * fourier_character N (ι n) z =
      exp (Real.pi * I * (u n ⬝ᵥ τ *ᵥ u n) +
        2 * Real.pi * I * (u n ⬝ᵥ fun j => z j + ((c.2 j : ℕ) : ℂ) / N)) := by
    intro z n
    have key : (∑ j, ((ι n j : ℤ) : ℂ) * z j) / N = ∑ j, u n j * z j := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [ι, u]
      push_cast
      field_simp
    rw [ht, fourier_character, ← exp_add, mul_div_assoc, key]
    congr 1
    simp only [dotProduct, mul_add, Finset.sum_add_distrib]
    ring
  have hsum : ∀ z, Summable fun n => ‖t n * fourier_character N (ι n) z‖ := by
    intro z
    refine (summable_norm_theta_derivative 0 hτ (fun j => ((c.1 j : ℕ) : ℝ) / N)
      (fun j => z j + ((c.2 j : ℕ) : ℂ) / N)).congr fun n => ?_
    rw [h_loc_5629]
    simp only [weighted_degree_1, Multiset.map_zero, Multiset.prod_zero, one_mul, theta_series_lattice_term,
      Complex.ofReal_add, Complex.ofReal_div, Complex.ofReal_intCast, Complex.ofReal_natCast, u]
  have hθ : ∀ z, HasSum (fun n => t n * fourier_character N (ι n) z) (the_102 N τ z c) := by
    intro z
    convert (hsum z).of_norm.hasSum using 1
    simp only [the_102, h_loc_5629, u]
  refine ⟨Function.extend ι t 0, fun z => ?_⟩
  have ring_hom_ext_of_surjective_mod : (fun m => Function.extend ι t 0 m * fourier_character N m z) =
      Function.extend ι (fun n => t n * fourier_character N (ι n) z) 0 := by
    funext m
    by_cases hm : ∃ n, ι n = m
    · obtain ⟨n, rfl⟩ := hm
      rw [hinj.extend_apply, hinj.extend_apply]
    · simp [Function.extend_apply' _ _ _ hm]
  have h_loc_6881 : (fun m => ‖Function.extend ι t 0 m * fourier_character N m z‖) =
      Function.extend ι (fun n => ‖t n * fourier_character N (ι n) z‖) 0 := by
    funext m
    by_cases hm : ∃ n, ι n = m
    · obtain ⟨n, rfl⟩ := hm
      rw [hinj.extend_apply, hinj.extend_apply]
    · simp [Function.extend_apply' _ _ _ hm]
  exact ⟨h_loc_6881 ▸ (summable_extend_zero hinj).mpr (hsum z),
    ring_hom_ext_of_surjective_mod ▸ (hasSum_extend_zero hinj).mpr (hθ z)⟩

private lemma has_fourier_expansion_theta_polynomial {N : ℕ} (hN : N ≠ 0) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : Siegel_1 τ) (G : MvPolynomial (Der_100 g N) ℂ) :
    ∃ a, has_fourier_expansion_2 N (fun z => eval (theta_coordinates N τ z) G) a := by
  have h_loc_24996 : (fun z => eval (theta_coordinates N τ z) G) =
      fun z => ∑ d ∈ G.support, G.coeff d * ∏ c, the_102 N τ z c ^ d c := by
    funext z
    rw [eval_eq']
    rfl
  rw [h_loc_24996]
  refine has_fourier_expansion_finset_sum _ _ fun d _ => ?_
  obtain ⟨a, ha⟩ := has_fourier_expansion_finset_prod Finset.univ
    (fun c z => the_102 N τ z c ^ d c)
    fun c _ => has_fourier_expansion_pow (has_fourier_expansion_theta hN hτ c) (d c)
  exact ⟨_, ha.expansion_const_mul (G.coeff d)⟩

private lemma eval_smul_of_homogeneous_ternary {σ : Type*} [Finite σ] {G : MvPolynomial σ ℂ}
    {k : ℕ} (hG : G.IsHomogeneous k) (c : ℂ) (x : σ → ℂ) :
    eval (c • x) G = c ^ k * eval x G := by
  have := Fintype.ofFinite σ
  rw [eval_eq', eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have exists_weighted_homogeneous_monic_relation : ∑ i, d i = k := by
    have := hG (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, exists_weighted_homogeneous_monic_relation]
  ring

private lemma theta_value_period_translation {N : ℕ} (hN : N ≠ 0) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : τ.IsSymm) (p : Fin g → ℤ) (z : Fin g → ℂ) (c : Der_100 g N) :
    the_102 N τ (z + weierstrass_uniformization_point τ (fun j => (N : ℤ) * p j) 0) c =
      exp (-(Real.pi * I * ((fun j => (((N : ℤ) * p j : ℤ) : ℂ)) ⬝ᵥ
          τ *ᵥ fun j => (((N : ℤ) * p j : ℤ) : ℂ))) -
        2 * Real.pi * I * ((fun j => (((N : ℤ) * p j : ℤ) : ℂ)) ⬝ᵥ z)) *
        the_102 N τ z c := by
  rw [real_matrix_condition_1 g N τ z _ 0 c hτ]
  congr 1
  rw [Complex.exp_eq_exp_iff_exists_int]
  refine ⟨-∑ j, p j * ((c.2 j : ℕ) : ℤ), ?_⟩
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have h1 : ∑ j, ((N : ℂ) * (p j : ℂ)) * (((c.2 j : ℕ) : ℂ) / N) =
      ∑ j, (p j : ℂ) * ((c.2 j : ℕ) : ℂ) :=
    Finset.sum_congr rfl fun j _ => by field_simp
  simp only [dotProduct, Pi.zero_apply, Int.cast_zero, mul_zero, Finset.sum_const_zero,
    mul_add, Finset.sum_add_distrib]
  push_cast
  rw [h1]
  ring

private def theta_fourier_term (N k : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (p : Fin g → ℤ) : ℂ :=
  exp (-(k : ℂ) * (Real.pi * I * ((fun j => (((N : ℤ) * p j : ℤ) : ℂ)) ⬝ᵥ
    τ *ᵥ fun j => (((N : ℤ) * p j : ℤ) : ℂ))))

private lemma uniformization_point_period_translation {N k : ℕ} (hN : N ≠ 0) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : τ.IsSymm) {G : MvPolynomial (Der_100 g N) ℂ} (hG : G.IsHomogeneous k)
    (p : Fin g → ℤ) (z : Fin g → ℂ) :
    eval (theta_coordinates N τ (z + weierstrass_uniformization_point τ (fun j => (N : ℤ) * p j) 0)) G =
      theta_fourier_term N k τ p * fourier_character N (-fun j => ((k * N ^ 2 : ℕ) : ℤ) * p j) z *
        eval (theta_coordinates N τ z) G := by
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have weierstrass_root_parameters : theta_coordinates N τ (z + weierstrass_uniformization_point τ (fun j => (N : ℤ) * p j) 0) =
      exp (-(Real.pi * I * ((fun j => (((N : ℤ) * p j : ℤ) : ℂ)) ⬝ᵥ
          τ *ᵥ fun j => (((N : ℤ) * p j : ℤ) : ℂ))) -
        2 * Real.pi * I * ((fun j => (((N : ℤ) * p j : ℤ) : ℂ)) ⬝ᵥ z)) •
        theta_coordinates N τ z := by
    funext c
    rw [Pi.smul_apply, smul_eq_mul]
    exact theta_value_period_translation hN hτ p z c
  rw [weierstrass_root_parameters, eval_smul_of_homogeneous_ternary hG, ← exp_nat_mul, theta_fourier_term, fourier_character, ← exp_add]
  congr 2
  have h1 : ∑ j, ((-(((k * N ^ 2 : ℕ) : ℤ) * p j) : ℤ) : ℂ) * z j =
      -((k : ℂ) * N ^ 2) * ∑ j, (p j : ℂ) * z j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast
    ring
  have h2 : ∑ j, (((N : ℤ) * p j : ℤ) : ℂ) * z j = (N : ℂ) * ∑ j, (p j : ℂ) * z j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast
    ring
  simp only [Pi.neg_apply, dotProduct] at *
  rw [h1, h2]
  field_simp
  ring

private lemma has_fourier_expansion_2.fourier_coeff_translate {N : ℕ} (hN : N ≠ 0) {f : (Fin g → ℂ) → ℂ}
    {a : (Fin g → ℤ) → ℂ} (ha : has_fourier_expansion_2 N f a) (w : Fin g → ℂ) (c : ℂ)
    (s : Fin g → ℤ) (hf : ∀ z, f (z + w) = c * fourier_character N (-s) z * f z) (m : Fin g → ℤ) :
    a m * fourier_character N m w = c * a (m + s) := by
  have h1 : has_fourier_expansion_2 N (fun z => f (z + w)) (fun m => a m * fourier_character N m w) := by
    intro z
    have e : ∀ m, a m * fourier_character N m w * fourier_character N m z =
        a m * fourier_character N m (z + w) := fun m => by
      rw [fourier_character_add_2]
      ring
    simp only [e]
    exact ha (z + w)
  have h2 : has_fourier_expansion_2 N (fun z => f (z + w)) (fun m => c * a (m + s)) := by
    intro z
    have e : ∀ m, c * a (m + s) * fourier_character N m z =
        c * fourier_character N (-s) z * (a (m + s) * fourier_character N (m + s) z) := fun m => by
      rw [fourier_character_add_1]
      linear_combination (-(c * a (m + s) * fourier_character N m z)) * fourier_character_neg_mul N s z
    simp only [e]
    constructor
    · have := ((Equiv.addRight s).summable_iff
        (f := fun m => ‖a m * fourier_character N m z‖)).mpr (ha z).1
      exact (this.mul_left ‖c * fourier_character N (-s) z‖).congr fun m => by simp
    · rw [hf z]
      exact (((Equiv.addRight s).hasSum_iff
        (f := fun m => a m * fourier_character N m z)).mpr (ha z).2).mul_left _
  exact congrFun (h1.plane_interpolation_bound hN h2) m

private lemma theta_polynomial_span {N k : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ}
    {f : (Fin g → ℂ) → ℂ}
    (hf : f ∈ Submodule.span ℂ {f : (Fin g → ℂ) → ℂ |
      ∃ G : MvPolynomial (Der_100 g N) ℂ, G.IsHomogeneous k ∧
        f = fun z => eval (theta_coordinates N τ z) G}) :
    ∃ G : MvPolynomial (Der_100 g N) ℂ, G.IsHomogeneous k ∧
      f = fun z => eval (theta_coordinates N τ z) G := by
  induction hf using Submodule.span_induction with
  | mem x hx => exact hx
  | zero => exact ⟨0, isHomogeneous_zero _ _ _, by funext z; simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨G, hG, rfl⟩ := hx
    obtain ⟨H, hH, rfl⟩ := hy
    exact ⟨G + H, hG.add hH, by funext z; simp⟩
  | smul r x _ hx =>
    obtain ⟨G, hG, rfl⟩ := hx
    exact ⟨C r * G, hG.C_mul r, by funext z; simp⟩

private lemma exists_residue_add_multiple {K : ℕ} (hK : 0 < K) (m : Fin g → ℤ) :
    ∃ (r : Fin g → Fin K) (p : Fin g → ℤ),
      m = (fun j => ((r j : ℕ) : ℤ)) + fun j => (K : ℤ) * p j := by
  have hK' : (0 : ℤ) < K := by exact_mod_cast hK
  refine ⟨fun j => ⟨(m j % K).toNat, ?_⟩, fun j => m j / K, ?_⟩
  · have h1 := Int.emod_nonneg (m j) hK'.ne'
    have h2 := Int.emod_lt_of_pos (m j) hK'
    omega
  · funext j
    simp only [Pi.add_apply]
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hK'.ne')]
    exact (Int.emod_add_mul_ediv (m j) K).symm

private def ternary_weighted_coordinate (N : ℕ) (f : (Fin g → ℂ) → ℂ) : (Fin g → ℤ) → ℂ := by
  classical
  exact if h : ∃ a, has_fourier_expansion_2 N f a then h.choose else 0

private lemma fourier_coeff_eq_of_expansion {N : ℕ} (hN : N ≠ 0) {f : (Fin g → ℂ) → ℂ}
    {a : (Fin g → ℤ) → ℂ} (ha : has_fourier_expansion_2 N f a) : ternary_weighted_coordinate N f = a := by
  have h : ∃ a, has_fourier_expansion_2 N f a := ⟨a, ha⟩
  simp only [ternary_weighted_coordinate, h, ↓reduceDIte]
  exact h.choose_spec.plane_interpolation_bound hN ha

theorem number_field_measure_condition_holds : model_measure_condition := by
  classical
  intro g N k τ hN hk hτ
  have lie_103 : N ≠ 0 := hN.ne'
  have hK : 0 < k * N ^ 2 := by positivity
  set V := Submodule.span ℂ {f : (Fin g → ℂ) → ℂ |
      ∃ G : MvPolynomial (Der_100 g N) ℂ, G.IsHomogeneous k ∧
        f = fun z => eval (theta_coordinates N τ z) G} with hV
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : ∀ f ∈ V, has_fourier_expansion_2 N f (ternary_weighted_coordinate N f) := by
    intro f hf
    obtain ⟨G, -, rfl⟩ := theta_polynomial_span hf
    obtain ⟨a, ha⟩ := has_fourier_expansion_theta_polynomial lie_103 hτ G
    rwa [fourier_coeff_eq_of_expansion lie_103 ha]
  let Φ : V →ₗ[ℂ] (Fin g → Fin (k * N ^ 2)) → ℂ :=
    { toFun := fun f r => ternary_weighted_coordinate N f (fun j => ((r j : ℕ) : ℤ))
      map_add' := fun f h => by
        funext r
        have := fourier_coeff_eq_of_expansion lie_103 ((parabolic_lie_automorphism_exp_of_nilpotent_ad f f.2).add (parabolic_lie_automorphism_exp_of_nilpotent_ad h h.2))
        change ternary_weighted_coordinate N
          (fun z => (f : (Fin g → ℂ) → ℂ) z + (h : (Fin g → ℂ) → ℂ) z) _ = _
        rw [this]
        rfl
      map_smul' := fun c f => by
        funext r
        have := fourier_coeff_eq_of_expansion lie_103 ((parabolic_lie_automorphism_exp_of_nilpotent_ad f f.2).expansion_const_mul c)
        change ternary_weighted_coordinate N (fun z => c * (f : (Fin g → ℂ) → ℂ) z) _ = _
        rw [this]
        rfl }
  have hinj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro f eq_zero_of_rat_mul_integral
    obtain ⟨G, hG, hfG⟩ := theta_polynomial_span f.2
    have ha := parabolic_lie_automorphism_exp_of_nilpotent_ad f f.2
    have hres : ∀ r : Fin g → Fin (k * N ^ 2),
        ternary_weighted_coordinate N (f : (Fin g → ℂ) → ℂ) (fun j => ((r j : ℕ) : ℤ)) = 0 :=
      fun r => congrFun eq_zero_of_rat_mul_integral r
    have hqp : ∀ (p : Fin g → ℤ) (z : Fin g → ℂ),
        (f : (Fin g → ℂ) → ℂ) (z + weierstrass_uniformization_point τ (fun j => (N : ℤ) * p j) 0) =
          theta_fourier_term N k τ p * fourier_character N (-fun j => ((k * N ^ 2 : ℕ) : ℤ) * p j) z *
            (f : (Fin g → ℂ) → ℂ) z := by
      intro p z
      rw [hfG]
      exact uniformization_point_period_translation lie_103 hτ.1 hG p z
    have house_zero_2 : ∀ m, ternary_weighted_coordinate N (f : (Fin g → ℂ) → ℂ) m = 0 := by
      intro m
      obtain ⟨r, p, rfl⟩ := exists_residue_add_multiple hK m
      have h1 := ha.fourier_coeff_translate lie_103 _ _ _ (hqp p) (fun j => ((r j : ℕ) : ℤ))
      rw [hres r, zero_mul] at h1
      have hF : theta_fourier_term N k τ p ≠ 0 := exp_ne_zero _
      exact (mul_eq_zero.mp h1.symm).resolve_left hF
    apply Subtype.ext
    funext z
    have h := (ha z).2
    simp only [house_zero_2, zero_mul] at h
    rw [Submodule.coe_zero, Pi.zero_apply]
    exact h.unique hasSum_zero
  calc Module.finrank ℂ V ≤ Module.finrank ℂ ((Fin g → Fin (k * N ^ 2)) → ℂ) :=
        LinearMap.finrank_le_finrank_of_injective hinj
    _ = (k * N ^ 2) ^ g := by simp [Module.finrank_fintype_fun_eq_card]

end w_arith.AbelianHeights_1
