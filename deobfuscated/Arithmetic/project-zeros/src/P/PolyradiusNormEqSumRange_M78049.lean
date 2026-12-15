module
public import P.IntegralLieMatrixRealization_M45919
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.Degree.Support
public import Mathlib.Algebra.Ring.GeomSum

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.AdicLiftingConditions.PolynomialDeterminants.PolynomialProduct_1

open ExtendedRiemannHypothesis_1.AdicLiftingConditions.PolynomialDeterminants Polynomial

def polyradius_norm (W : ℤ) (f : ℤ[X]) : ℤ := ∑ s ∈ Finset.range (f.natDegree + 1), |f.coeff s| * W ^ s

theorem polyradius_norm_eq_sum_range (W : ℤ) {f : ℤ[X]} {N : ℕ} (hN : f.natDegree < N) :
    polyradius_norm W f = ∑ s ∈ Finset.range N, |f.coeff s| * W ^ s := by
  unfold polyradius_norm
  apply Finset.sum_subset (fun s hs => by simp only [Finset.mem_range] at hs ⊢; omega)
  intro s _ hs
  rw [Finset.mem_range, not_lt] at hs
  rw [coeff_eq_zero_of_natDegree_lt (by omega), abs_zero, zero_mul]

theorem polyradius_norm_nonneg {W : ℤ} (hW : 0 ≤ W) (f : ℤ[X]) : 0 ≤ polyradius_norm W f :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (pow_nonneg hW _)

theorem polyradius_norm_one (W : ℤ) : polyradius_norm W 1 = 1 := by
  simp [polyradius_norm]

theorem polyradius_norm_add_le {W : ℤ} (hW : 0 ≤ W) (f g : ℤ[X]) :
    polyradius_norm W (f + g) ≤ polyradius_norm W f + polyradius_norm W g := by
  have hN : (f + g).natDegree < f.natDegree + g.natDegree + 1 :=
    lt_of_le_of_lt (natDegree_add_le f g) (max_lt (by omega) (by omega))
  rw [polyradius_norm_eq_sum_range W hN, polyradius_norm_eq_sum_range W (f := f) (N := f.natDegree + g.natDegree + 1) (by omega),
    polyradius_norm_eq_sum_range W (f := g) (N := f.natDegree + g.natDegree + 1) (by omega), ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun s _ => ?_
  rw [coeff_add, ← add_mul]
  exact mul_le_mul_of_nonneg_right (abs_add_le _ _) (pow_nonneg hW _)

theorem polyradius_norm_neg (W : ℤ) (f : ℤ[X]) : polyradius_norm W (-f) = polyradius_norm W f := by
  simp [polyradius_norm]

theorem polyradius_norm_const_mul (W a : ℤ) (f : ℤ[X]) : polyradius_norm W (C a * f) ≤ |a| * polyradius_norm W f := by
  rw [polyradius_norm_eq_sum_range W (f := C a * f) (N := f.natDegree + 1)
    (lt_of_le_of_lt (natDegree_C_mul_le a f) (by omega)), polyradius_norm, Finset.mul_sum]
  refine le_of_eq (Finset.sum_congr rfl fun s _ => ?_)
  rw [coeff_C_mul, abs_mul, mul_assoc]

theorem polyradius_norm_x_mul (W : ℤ) (f : ℤ[X]) : polyradius_norm W (X * f) ≤ W * polyradius_norm W f := by
  have hN : (X * f).natDegree < f.natDegree + 1 + 1 := by
    have h1 := natDegree_mul_le (p := (X : ℤ[X])) (q := f)
    have h2 : (X : ℤ[X]).natDegree ≤ 1 := natDegree_X_le
    omega
  rw [polyradius_norm_eq_sum_range W hN, Finset.sum_range_succ', coeff_X_mul_zero, abs_zero, zero_mul, add_zero,
    polyradius_norm, Finset.mul_sum]
  refine le_of_eq (Finset.sum_congr rfl fun s _ => ?_)
  rw [coeff_X_mul, pow_succ]
  ring

theorem polyradius_norm_linear_mul_le {H c : ℤ} (hH : 0 ≤ H) (hc : |c| ≤ H) (g : ℤ[X]) :
    polyradius_norm (2 * H) ((X - C c) * g) ≤ 3 * H * polyradius_norm (2 * H) g := by
  have h0 := polyradius_norm_nonneg (by linarith : (0 : ℤ) ≤ 2 * H) g
  have e : (X - C c) * g = X * g + C (-c) * g := by rw [C_neg]; ring
  rw [e]
  have h1 := polyradius_norm_add_le (by linarith : (0 : ℤ) ≤ 2 * H) (X * g) (C (-c) * g)
  have h2 := polyradius_norm_x_mul (2 * H) g
  have h3 := polyradius_norm_const_mul (2 * H) (-c) g
  rw [abs_neg] at h3
  nlinarith [mul_le_mul_of_nonneg_right hc h0]

theorem polyradius_norm_prod_linear_mul_le {ι : Type*} [DecidableEq ι] {H : ℤ} (hH : 0 ≤ H) (c : ι → ℤ)
    (s : Finset ι) (hc : ∀ i ∈ s, |c i| ≤ H) (g : ℤ[X]) :
    polyradius_norm (2 * H) ((∏ i ∈ s, (X - C (c i))) * g) ≤ (3 * H) ^ s.card * polyradius_norm (2 * H) g := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, mul_assoc, pow_succ]
    have hs : ∀ i ∈ s, |c i| ≤ H := fun i hi => hc i (Finset.mem_insert_of_mem hi)
    calc polyradius_norm (2 * H) ((X - C (c a)) * ((∏ i ∈ s, (X - C (c i))) * g))
        ≤ 3 * H * polyradius_norm (2 * H) ((∏ i ∈ s, (X - C (c i))) * g) :=
          polyradius_norm_linear_mul_le hH (hc a (Finset.mem_insert_self a s)) _
      _ ≤ 3 * H * ((3 * H) ^ s.card * polyradius_norm (2 * H) g) :=
          mul_le_mul_of_nonneg_left (ih hs) (by linarith)
      _ = (3 * H) ^ s.card * (3 * H) * polyradius_norm (2 * H) g := by ring

theorem polyradius_norm_pow_mul_le {W M : ℤ} {p : ℤ[X]} (hM : 0 ≤ M)
    (hp : ∀ g, polyradius_norm W (p * g) ≤ M * polyradius_norm W g) (n : ℕ) (g : ℤ[X]) :
    polyradius_norm W (p ^ n * g) ≤ M ^ n * polyradius_norm W g := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_assoc, pow_succ', mul_assoc]
    exact (hp _).trans (mul_le_mul_of_nonneg_left ih hM)

theorem mixed_geom_sum_le_pow {H : ℤ} (hH : 1 ≤ H) (i : ℕ) :
    ∑ n ∈ Finset.range i, (2 * H) ^ n * H ^ (i - 1 - n) ≤ (2 * H) ^ i := by
  have e := geom_sum₂_mul (2 * H) H i
  have hS : 0 ≤ ∑ n ∈ Finset.range i, (2 * H) ^ n * H ^ (i - 1 - n) :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg (by linarith) _)
  have h_loc_23133 : 0 ≤ H ^ i := pow_nonneg (by linarith) _
  have e2 : 2 * H - H = H := by ring
  rw [e2] at e
  nlinarith [mul_le_mul_of_nonneg_left hH hS]

theorem polyradius_norm_div_linear {H c : ℤ} (hH : 1 ≤ H) (hc : |c| ≤ H) (f : ℤ[X]) :
    polyradius_norm (2 * H) (f /ₘ (X - C c)) ≤ polyradius_norm (2 * H) f := by
  have hq : (f /ₘ (X - C c)).natDegree < f.natDegree + 1 := by
    rw [natDegree_divByMonic f (monic_X_sub_C c)]; omega
  rw [polyradius_norm_eq_sum_range _ hq, polyradius_norm]
  have step : ∀ n ∈ Finset.range (f.natDegree + 1), |(f /ₘ (X - C c)).coeff n| * (2 * H) ^ n ≤
      ∑ i ∈ Finset.range (f.natDegree + 1),
        (if n < i then |f.coeff i| * ((2 * H) ^ n * H ^ (i - 1 - n)) else 0) := by
    intro n _
    rw [coeff_divByMonic_X_sub_C]
    have e : ∑ i ∈ Finset.Icc (n + 1) f.natDegree, c ^ (i - (n + 1)) * f.coeff i =
        ∑ i ∈ (Finset.range (f.natDegree + 1)).filter (fun i => n < i), c ^ (i - (n + 1)) * f.coeff i := by
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext i
      simp only [Finset.mem_Icc, Finset.mem_filter, Finset.mem_range]
      omega
    rw [e, Finset.sum_filter]
    refine (mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _)
      (pow_nonneg (by linarith) _)).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    split_ifs with h
    · rw [abs_mul, abs_pow]
      have h1 : |c| ^ (i - (n + 1)) ≤ H ^ (i - 1 - n) := by
        rw [show i - (n + 1) = i - 1 - n by omega]
        exact pow_le_pow_left₀ (abs_nonneg c) hc _
      have h2 : 0 ≤ |f.coeff i| := abs_nonneg _
      have h3 : 0 ≤ (2 * H) ^ n := pow_nonneg (by linarith) _
      calc |c| ^ (i - (n + 1)) * |f.coeff i| * (2 * H) ^ n
          ≤ H ^ (i - 1 - n) * |f.coeff i| * (2 * H) ^ n := by gcongr
        _ = |f.coeff i| * ((2 * H) ^ n * H ^ (i - 1 - n)) := by ring
    · simp
  calc ∑ n ∈ Finset.range (f.natDegree + 1), |(f /ₘ (X - C c)).coeff n| * (2 * H) ^ n
      ≤ ∑ n ∈ Finset.range (f.natDegree + 1), ∑ i ∈ Finset.range (f.natDegree + 1),
          (if n < i then |f.coeff i| * ((2 * H) ^ n * H ^ (i - 1 - n)) else 0) :=
        Finset.sum_le_sum step
    _ = ∑ i ∈ Finset.range (f.natDegree + 1),
          |f.coeff i| * ∑ n ∈ Finset.range i, (2 * H) ^ n * H ^ (i - 1 - n) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [Finset.mul_sum, ← Finset.sum_filter]
        apply Finset.sum_congr _ (fun _ _ => rfl)
        ext n
        simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
        omega
    _ ≤ ∑ i ∈ Finset.range (f.natDegree + 1), |f.coeff i| * (2 * H) ^ i :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (mixed_geom_sum_le_pow hH i) (abs_nonneg _)

theorem div_monic_mul_eq_iterated {p q : ℤ[X]} (hp : p.Monic) (hq : q.Monic) (f : ℤ[X]) :
    f /ₘ (p * q) = (f /ₘ p) /ₘ q := by
  refine (div_modByMonic_unique ((f /ₘ p) /ₘ q) (p * ((f /ₘ p) %ₘ q) + f %ₘ p) (hp.mul hq)
    ⟨?_, ?_⟩).1
  · calc p * ((f /ₘ p) %ₘ q) + f %ₘ p + p * q * ((f /ₘ p) /ₘ q)
        = f %ₘ p + p * ((f /ₘ p) %ₘ q + q * ((f /ₘ p) /ₘ q)) := by ring
      _ = f := by rw [modByMonic_add_div (f /ₘ p) q, modByMonic_add_div f p]
  · refine lt_of_le_of_lt (degree_add_le _ _) (max_lt ?_ ?_)
    · by_cases h0 : (f /ₘ p) %ₘ q = 0
      · rw [h0, mul_zero, degree_zero]
        exact bot_lt_iff_ne_bot.mpr (by rw [Ne, degree_eq_bot]; exact (hp.mul hq).ne_zero)
      · apply degree_lt_degree
        rw [natDegree_mul hp.ne_zero h0, hp.natDegree_mul hq]
        have := natDegree_lt_natDegree h0 (degree_modByMonic_lt _ hq)
        omega
    · exact lt_of_lt_of_le (degree_modByMonic_lt _ hp) (degree_le_mul_left p hq.ne_zero)

theorem polyradius_norm_div_prod_linear {ι : Type*} [DecidableEq ι] {H : ℤ} (hH : 1 ≤ H) (c : ι → ℤ)
    (s : Finset ι) (hc : ∀ i ∈ s, |c i| ≤ H) :
    ∀ f : ℤ[X], polyradius_norm (2 * H) (f /ₘ ∏ i ∈ s, (X - C (c i))) ≤ polyradius_norm (2 * H) f := by
  induction s using Finset.induction_on with
  | empty => intro f; simp
  | @insert a s ha ih =>
    intro f
    rw [Finset.prod_insert ha, div_monic_mul_eq_iterated (monic_X_sub_C _)
      (monic_prod_of_monic _ _ fun i _ => monic_X_sub_C (c i))]
    exact (ih (fun i hi => hc i (Finset.mem_insert_of_mem hi)) _).trans
      (polyradius_norm_div_linear hH (hc a (Finset.mem_insert_self a s)) f)

theorem polyradius_norm_div_pow {W : ℤ} {P : ℤ[X]} (hP : P.Monic)
    (h : ∀ f, polyradius_norm W (f /ₘ P) ≤ polyradius_norm W f) (j : ℕ) :
    ∀ f : ℤ[X], polyradius_norm W (f /ₘ P ^ j) ≤ polyradius_norm W f := by
  induction j with
  | zero => intro f; simp
  | succ j ih =>
    intro f
    rw [pow_succ', div_monic_mul_eq_iterated hP (hP.pow j)]
    exact (ih _).trans (h f)

theorem abs_coeff_le_polyradius_norm {W : ℤ} (hW : 1 ≤ W) (f : ℤ[X]) (i : ℕ) : |f.coeff i| ≤ polyradius_norm W f := by
  rw [polyradius_norm_eq_sum_range W (f := f) (N := f.natDegree + i + 1) (by omega)]
  calc |f.coeff i| ≤ |f.coeff i| * W ^ i := le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ hW)
    _ ≤ _ := Finset.single_le_sum (f := fun s => |f.coeff s| * W ^ s)
        (fun s _ => mul_nonneg (abs_nonneg _) (pow_nonneg (by linarith) _))
        (Finset.mem_range.mpr (by omega))

variable {k : ℕ} (node : Fin k → ℤ)

theorem abs_integral_matrix_entry_le {H : ℕ} (hH : 1 ≤ H) (hn : ∀ v, |node v| ≤ H) (b : ℕ)
    (x y : Fin (2 * b) × Fin k) : |Int_100 node b x y| ≤ (4 * H : ℤ) ^ (20 * k * b) := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by have := x.2.pos; omega⟩
  obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by have := x.1.pos; omega⟩
  have hE : Int_100 node (b' + 1) x y = (filtered_sign_index node ((X - C (node y.2)) ^ (y.1 : ℕ) *
      lagrange_numerator node y.2 ^ (2 * (b' + 1))) x.1).coeff x.2 := rfl
  rw [hE]
  set f : ℤ[X] := (X - C (node y.2)) ^ (y.1 : ℕ) * lagrange_numerator node y.2 ^ (2 * (b' + 1)) with hf
  have h1 : (1 : ℤ) ≤ H := by exact_mod_cast hH
  have h0 : (0 : ℤ) ≤ H := by linarith
  have hM : (0 : ℤ) ≤ 3 * H := by linarith
  have coefficient_linear_map_3 : ∀ v, ∀ g : ℤ[X], polyradius_norm (2 * (H : ℤ)) ((X - C (node v)) * g) ≤
      3 * H * polyradius_norm (2 * (H : ℤ)) g := fun v g => polyradius_norm_linear_mul_le h0 (hn v) g
  have h_le_5221 : ∀ v, ∀ g : ℤ[X], polyradius_norm (2 * (H : ℤ)) (lagrange_numerator node v * g) ≤
      (3 * H) ^ k' * polyradius_norm (2 * (H : ℤ)) g := by
    intro v g
    have := polyradius_norm_prod_linear_mul_le h0 node (Finset.univ.erase v) (fun i _ => hn i) g
    rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin,
      Nat.add_sub_cancel] at this
    unfold lagrange_numerator
    exact this
  have pairing_neg_left : polyradius_norm (2 * (H : ℤ)) f ≤ (3 * (H : ℤ)) ^ (2 * (b' + 1) * (k' + 1)) := by
    have e : f = (X - C (node y.2)) ^ (y.1 : ℕ) * (lagrange_numerator node y.2 ^ (2 * (b' + 1)) * 1) := by
      rw [mul_one]
    rw [e]
    calc _ ≤ (3 * (H : ℤ)) ^ (y.1 : ℕ) * polyradius_norm (2 * (H : ℤ)) (lagrange_numerator node y.2 ^ (2 * (b' + 1)) * 1) :=
          polyradius_norm_pow_mul_le hM (coefficient_linear_map_3 y.2) _ _
      _ ≤ (3 * (H : ℤ)) ^ (y.1 : ℕ) * (((3 * H) ^ k') ^ (2 * (b' + 1)) * polyradius_norm (2 * (H : ℤ)) 1) :=
          mul_le_mul_of_nonneg_left (polyradius_norm_pow_mul_le (pow_nonneg hM _) (h_le_5221 y.2) _ _)
            (pow_nonneg hM _)
      _ = (3 * (H : ℤ)) ^ ((y.1 : ℕ) + k' * (2 * (b' + 1))) := by
          rw [polyradius_norm_one, mul_one, ← pow_mul, pow_add]
      _ ≤ _ := pow_le_pow_right₀ (by linarith) (by have := y.1.isLt; nlinarith)
  have hPi : ∀ g : ℤ[X], polyradius_norm (2 * (H : ℤ)) (auxiliary_int_polynomial node * g) ≤
      (3 * H) ^ (k' + 1) * polyradius_norm (2 * (H : ℤ)) g := by
    intro g
    have := polyradius_norm_prod_linear_mul_le h0 node Finset.univ (fun i _ => hn i) g
    rw [Finset.card_univ, Fintype.card_fin] at this
    unfold auxiliary_int_polynomial
    exact this
  have h_monic_43 : (auxiliary_int_polynomial node).Monic := by
    unfold auxiliary_int_polynomial
    exact monic_prod_of_monic _ _ fun i _ => monic_X_sub_C _
  have h_loc_9961 : ∀ g : ℤ[X], polyradius_norm (2 * (H : ℤ)) (g /ₘ auxiliary_int_polynomial node) ≤ polyradius_norm (2 * (H : ℤ)) g := by
    intro g
    unfold auxiliary_int_polynomial
    exact polyradius_norm_div_prod_linear h1 node Finset.univ (fun i _ => hn i) g
  have hg := polyradius_norm_div_pow h_monic_43 h_loc_9961 (x.1 : ℕ) f
  have hd : polyradius_norm (2 * (H : ℤ)) (filtered_sign_index node f x.1) ≤
      (1 + (3 * (H : ℤ)) ^ (k' + 1)) * polyradius_norm (2 * (H : ℤ)) f := by
    have e : filtered_sign_index node f x.1 = f /ₘ auxiliary_int_polynomial node ^ (x.1 : ℕ) +
        -(auxiliary_int_polynomial node * ((f /ₘ auxiliary_int_polynomial node ^ (x.1 : ℕ)) /ₘ auxiliary_int_polynomial node)) := by
      rw [filtered_sign_index, modByMonic_eq_sub_mul_div, sub_eq_add_neg]
    rw [e]
    have a1 := polyradius_norm_add_le (by linarith : (0 : ℤ) ≤ 2 * H) (f /ₘ auxiliary_int_polynomial node ^ (x.1 : ℕ))
      (-(auxiliary_int_polynomial node * ((f /ₘ auxiliary_int_polynomial node ^ (x.1 : ℕ)) /ₘ auxiliary_int_polynomial node)))
    rw [polyradius_norm_neg] at a1
    have a2 := hPi ((f /ₘ auxiliary_int_polynomial node ^ (x.1 : ℕ)) /ₘ auxiliary_int_polynomial node)
    have a3 := h_loc_9961 (f /ₘ auxiliary_int_polynomial node ^ (x.1 : ℕ))
    have le_one_sub_inv_mul : (0 : ℤ) ≤ (3 * H) ^ (k' + 1) := pow_nonneg hM _
    nlinarith [mul_le_mul_of_nonneg_left (a3.trans hg) le_one_sub_inv_mul]
  refine (abs_coeff_le_polyradius_norm (by linarith : (1 : ℤ) ≤ 2 * H) _ _).trans (hd.trans ?_)
  have eq_zero_of_rat_mul_integral : 0 ≤ polyradius_norm (2 * (H : ℤ)) f := polyradius_norm_nonneg (by linarith) f
  have c1 : 1 + (3 * (H : ℤ)) ^ (k' + 1) ≤ (4 * H) ^ (k' + 1) := by
    have h5 := pow_add_pow_le hM h0 (by omega : k' + 1 ≠ 0)
    have abv_100 : (1 : ℤ) ≤ (H : ℤ) ^ (k' + 1) := one_le_pow₀ h1
    have finite_prime_condition_of_max_valuation_diff : 3 * (H : ℤ) + H = 4 * H := by ring
    rw [finite_prime_condition_of_max_valuation_diff] at h5
    linarith
  have c2 : (3 * (H : ℤ)) ^ (2 * (b' + 1) * (k' + 1)) ≤ (4 * H) ^ (2 * (b' + 1) * (k' + 1)) :=
    pow_le_pow_left₀ hM (by linarith) _
  calc (1 + (3 * (H : ℤ)) ^ (k' + 1)) * polyradius_norm (2 * (H : ℤ)) f
      ≤ (4 * (H : ℤ)) ^ (k' + 1) * (4 * H) ^ (2 * (b' + 1) * (k' + 1)) :=
        mul_le_mul c1 (pairing_neg_left.trans c2) eq_zero_of_rat_mul_integral (pow_nonneg (by linarith) _)
    _ = (4 * (H : ℤ)) ^ ((k' + 1) + 2 * (b' + 1) * (k' + 1)) := (pow_add _ _ _).symm
    _ ≤ (4 * (H : ℤ)) ^ (20 * (k' + 1) * (b' + 1)) :=
        pow_le_pow_right₀ (by linarith) (by nlinarith [Nat.zero_le (k' * b')])

end ExtendedRiemannHypothesis_1.AdicLiftingConditions.PolynomialDeterminants.PolynomialProduct_1
