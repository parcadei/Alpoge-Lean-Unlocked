import P.ExistsGeometricBoundOfGenerators_M55803

noncomputable section

namespace w_arith.SearchHeights_1

open MvPolynomial Module V.SchemeSetting_1

namespace polynomial_zero_condition_1

variable {K : Type} [Field K] [CharZero K]

def ChartedDeformationData (A : Subalgebra ℚ K) (q : PrimeSpectrum A) (y : K) : Prop :=
  ∃ s : A, s ∉ q.asIdeal ∧ (s : K) * y ∈ A

def local_submodule_condition (A : Subalgebra ℚ K) (q : PrimeSpectrum A) (L : Submodule A K) (y : K) : Prop :=
  ∃ s : A, s ∉ q.asIdeal ∧ (s : K) * y ∈ L

variable {A : Subalgebra ℚ K} {q : PrimeSpectrum A}

theorem one_not_mem_prime (q : PrimeSpectrum A) : (1 : A) ∉ q.asIdeal :=
  (Ideal.ne_top_iff_one _).1 q.2.ne_top

theorem mul_not_mem_prime {s s' : A} (hs : s ∉ q.asIdeal) (hs' : s' ∉ q.asIdeal) :
    s * s' ∉ q.asIdeal := fun h => (q.2.mem_or_mem h).elim hs hs'

theorem charted_deformation_of_mem {y : K} (h : y ∈ A) : ChartedDeformationData A q y :=
  ⟨1, one_not_mem_prime q, by simpa using h⟩

theorem ChartedDeformationData.mul {y y' : K} (h : ChartedDeformationData A q y) (h' : ChartedDeformationData A q y') : ChartedDeformationData A q (y * y') := by
  obtain ⟨s, hs, hsy⟩ := h
  obtain ⟨s', hs', h_loc_13130⟩ := h'
  refine ⟨s * s', mul_not_mem_prime hs hs', ?_⟩
  have := A.mul_mem hsy h_loc_13130
  push_cast
  convert this using 1
  ring

theorem charted_deformation_prod {ι : Type} (t : Finset ι) (y : ι → K) (h : ∀ i ∈ t, ChartedDeformationData A q (y i)) :
    ChartedDeformationData A q (∏ i ∈ t, y i) :=
  Finset.prod_induction _ _ (fun _ _ ha hb => ha.mul hb) (charted_deformation_of_mem A.one_mem) h

theorem local_submodule_of_mem {L : Submodule A K} {y : K} (h : y ∈ L) : local_submodule_condition A q L y :=
  ⟨1, one_not_mem_prime q, by simpa using h⟩

theorem local_submodule_condition.add {L : Submodule A K} {y y' : K} (h : local_submodule_condition A q L y)
    (h' : local_submodule_condition A q L y') : local_submodule_condition A q L (y + y') := by
  obtain ⟨s, hs, hsy⟩ := h
  obtain ⟨s', hs', h_loc_13130⟩ := h'
  refine ⟨s * s', mul_not_mem_prime hs hs', ?_⟩
  have := L.add_mem (L.smul_mem s' hsy) (L.smul_mem s h_loc_13130)
  rw [Subalgebra.smul_def, Subalgebra.smul_def] at this
  convert this using 1
  push_cast
  ring

theorem local_submodule_condition.mul {L : Submodule A K} {c y : K} (hc : ChartedDeformationData A q c) (h : local_submodule_condition A q L y) :
    local_submodule_condition A q L (c * y) := by
  obtain ⟨s, hs, aev_102⟩ := hc
  obtain ⟨s', hs', hsy⟩ := h
  refine ⟨s * s', mul_not_mem_prime hs hs', ?_⟩
  have := L.smul_mem (⟨_, aev_102⟩ : A) hsy
  rw [Subalgebra.smul_def] at this
  convert this using 1
  push_cast
  ring

theorem local_submodule_sum {L : Submodule A K} {ι : Type} (t : Finset ι) (y : ι → K)
    (h : ∀ i ∈ t, local_submodule_condition A q L (y i)) : local_submodule_condition A q L (∑ i ∈ t, y i) :=
  Finset.sum_induction _ _ (fun _ _ ha hb => ha.add hb) (local_submodule_of_mem L.zero_mem) h

theorem mem_submodule_of_local_mem (L : Submodule A K) (y : K) (h : ∀ q, local_submodule_condition A q L y) : y ∈ L := by
  let J : Ideal A := L.comap (LinearMap.toSpanSingleton A K y)
  have blo_104 : J = ⊤ := by
    by_contra blo_104
    obtain ⟨m, hm, h_mem_2078⟩ := Ideal.exists_le_maximal J blo_104
    obtain ⟨s, hs, hsy⟩ := h ⟨m, hm.isPrime⟩
    exact hs (h_mem_2078 (Submodule.mem_comap.2 (by simpa [Subalgebra.smul_def] using hsy)))
  have h1 : (1 : A) ∈ J := blo_104 ▸ Submodule.mem_top
  simpa [J, Submodule.mem_comap] using h1

theorem exists_derivation_coefficients {ι : Type} [Fintype ι] [DecidableEq ι] (u : ι → K) {p : K}
    (hp : p ∈ Algebra.adjoin ℚ (Set.range u)) :
    ∃ c : ι → K, (∀ j, c j ∈ Algebra.adjoin ℚ (Set.range u)) ∧
      ∀ D : Derivation ℚ K K, D p = ∑ j, c j * D (u j) := by
  induction hp using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    refine ⟨Pi.single j 1, fun i => ?_, fun D => by simp [Pi.single_apply]⟩
    by_cases h : i = j
    · simp [h]
    · simp [h]
  | algebraMap r =>
    exact ⟨0, fun _ => Subalgebra.zero_mem _, fun D => by rw [D.map_algebraMap]; simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨c, hc, hD⟩ := hx
    obtain ⟨c', hc', hD'⟩ := hy
    exact ⟨c + c', fun j => Subalgebra.add_mem _ (hc j) (hc' j),
      fun D => by simp [hD, hD', add_mul, Finset.sum_add_distrib]⟩
  | mul x y hxm h_loc_22616 hx hy =>
    obtain ⟨c, hc, hD⟩ := hx
    obtain ⟨c', hc', hD'⟩ := hy
    refine ⟨fun j => x * c' j + y * c j, fun j => Subalgebra.add_mem _
      (Subalgebra.mul_mem _ hxm (hc' j)) (Subalgebra.mul_mem _ h_loc_22616 (hc j)), fun D => ?_⟩
    rw [Derivation.leibniz, hD, hD', smul_eq_mul, smul_eq_mul, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring

theorem exists_local_derivation_coeffs {ι : Type} [Fintype ι] [DecidableEq ι] (u : ι → K)
    {q : PrimeSpectrum (Algebra.adjoin ℚ (Set.range u))} {z : K} (hz : ChartedDeformationData _ q z) :
    ∃ c : ι → K, (∀ j, ChartedDeformationData _ q (c j)) ∧ ∀ D : Derivation ℚ K K, D z = ∑ j, c j * D (u j) := by
  obtain ⟨s, hs, log_height_le_of_size_bound⟩ := hz
  obtain ⟨c, hc, hD⟩ := exists_derivation_coefficients u log_height_le_of_size_bound
  obtain ⟨c', hc', hD'⟩ := exists_derivation_coefficients u s.2
  have hs0 : (s : K) ≠ 0 := fun h => hs (by rw [show s = 0 from Subtype.ext h]; exact zero_mem _)
  refine ⟨fun j => (c j * s - s * z * c' j) / s ^ 2, fun j => ⟨s * s, mul_not_mem_prime hs hs, ?_⟩,
    fun D => ?_⟩
  · have : ((s * s : Algebra.adjoin ℚ (Set.range u)) : K) * ((c j * s - s * z * c' j) / s ^ 2) =
        c j * s - (s * z) * c' j := by
      push_cast
      field_simp
    rw [this]
    exact Subalgebra.sub_mem _ (Subalgebra.mul_mem _ (hc j) s.2) (Subalgebra.mul_mem _ log_height_le_of_size_bound (hc' j))
  · have h1 := hD D
    rw [Derivation.leibniz, hD' D, smul_eq_mul, smul_eq_mul] at h1
    have h2 : D z = (∑ j, c j * D (u j) - z * ∑ j, c' j * D (u j)) / s := by
      rw [eq_div_iff hs0]
      linear_combination h1
    rw [h2, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp

theorem complement_jacobian_eq_sum {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (δ : Fin n → Derivation ℚ K K) (u : ι → K) (z : Fin n → K) (c : Fin n → ι → K)
    (h : ∀ a l, δ l (z a) = ∑ j, c a j * δ l (u j)) :
    complement_jacobian δ z = ∑ J : Fin n → ι, (∏ a, c a (J a)) * complement_jacobian δ fun a => u (J a) := by
  unfold complement_jacobian
  have hM : (Matrix.of fun i j => δ j (z i)) = fun i => ∑ k, c i k • fun j => δ j (u k) := by
    ext i j
    simp [h]
  rw [hM]
  refine ((Matrix.detRowAlternating (R := K) (n := Fin n)).toMultilinearMap.map_sum
    (fun i k => c i k • fun j => δ j (u k))).trans (Finset.sum_congr rfl fun J _ => ?_)
  rw [MultilinearMap.map_smul_univ, smul_eq_mul]
  rfl

theorem local_jacobian_product_sum {n m : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (δ : Fin n → Derivation ℚ K K) (u : ι → K) (q : PrimeSpectrum (Algebra.adjoin ℚ (Set.range u)))
    {t : ℕ} (c : Fin t → K) (z : Fin t → Fin m → Fin n → K) (hc : ∀ a, ChartedDeformationData _ q (c a))
    (hz : ∀ a e i, ChartedDeformationData _ q (z a e i)) :
    local_submodule_condition _ q (Submodule.span (Algebra.adjoin ℚ (Set.range u))
      (Set.range fun I : Fin m → Fin n → ι => ∏ e, complement_jacobian δ fun a => u (I e a)))
      (∑ a, c a * ∏ e, complement_jacobian δ (z a e)) := by
  refine local_submodule_sum _ _ fun a _ => local_submodule_condition.mul (hc a) ?_
  choose C hC hCD using fun e i => exists_local_derivation_coeffs u (hz a e i)
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : ∀ e, complement_jacobian δ (z a e) =
      ∑ J : Fin n → ι, (∏ i, C e i (J i)) * complement_jacobian δ fun i => u (J i) :=
    fun e => complement_jacobian_eq_sum δ u (z a e) (C e) fun i l => hCD e i (δ l)
  simp_rw [parabolic_lie_automorphism_exp_of_nilpotent_ad]
  rw [Finset.prod_univ_sum]
  refine local_submodule_sum _ _ fun I _ => ?_
  rw [Finset.prod_mul_distrib]
  exact local_submodule_condition.mul (charted_deformation_prod _ _ fun e _ => charted_deformation_prod _ _ fun i _ => hC e i (I e i))
    (local_submodule_of_mem (Submodule.subset_span ⟨I, rfl⟩))

end polynomial_zero_condition_1

end w_arith.SearchHeights_1
