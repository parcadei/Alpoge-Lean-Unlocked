import P.SmoothDiscriminantChart_M72512

noncomputable section
namespace w_arith.FixedDegree_1
open MvPolynomial Ari_102.Pri_101.PolynomialElimination_2 w_arith.V w_arith.V.CoprimeSumHypotheses
open w_arith.exists_symplectic_action_with_shift.cartier_image_condition (AnalyticCoordinateData)

section Helpers
variable {p : ℕ} [Fact p.Prime] {m : ℕ}

private theorem truncate_eq_of_coeff_eq_2 {R : Type} [CommRing R] {n : ℕ} {a b : WittVector p R}
    (h : ∀ j < n, a.coeff j = b.coeff j) :
    WittVector.truncate n a = WittVector.truncate n b := by
  ext i
  simp only [WittVector.coeff_truncate]
  exact h i i.2

omit [Fact p.Prime] in
private theorem universal_witt_coeff {S ι : Type} [CommRing S] (l : ι) {j : ℕ} (hj : j < m + 1) :
    (exists_universal_support_polynomial p (fun _ : ι => m + 1) S l).coeff j = X (⟨(l, j), hj⟩ : RelationTerm fun _ : ι => m + 1) := by
  simp only [exists_universal_support_polynomial, WittVector.coeff_mk, hj, ↓reduceDIte]
  rfl

omit [Fact p.Prime] in
private theorem ev_const {K S ι : Type} [CommRing K] [CommRing S] [Algebra K S] {dep : ι → ℕ}
    (z : WittCoordinateLift p ι S) (c : K) : ev K dep z (C c) = algebraMap K S c := by
  simp [ev]

private theorem polynomial_atlas_map_compatibility {K S S' ι κ : Type} [Field K] [CommRing S] [Algebra K S]
    [CommRing S'] [Algebra K S'] [Fintype κ]
    (F : (Pol_101 S fun _ : κ => m + 1) →ₐ[K] Pol_101 S' fun _ : κ => m + 1) (f : S → S')
    (hC : ∀ s, F (C s) = C (f s)) (hX : ∀ v, F (X v) = X v)
    {x : WittCoordinateLift p ι S} {ν : Matrix ι κ (WittVector p S)} {x' : WittCoordinateLift p ι S'}
    {ν' : Matrix ι κ (WittVector p S')}
    (hx : ∀ l, ∀ j < m + 1, f ((x l).coeff j) = (x' l).coeff j)
    (hν : ∀ l k, ∀ j < m + 1, f ((ν l k).coeff j) = (ν' l k).coeff j) (Q : AnalyticCoordinateData K (m + 1) ι) :
    F (map_of_equiv_add_smul p m x ν Q) = map_of_equiv_add_smul p m x' ν' Q := by
  unfold map_of_equiv_add_smul
  rw [map_coordinate_eval]
  refine DFunLike.congr_fun (ev_eq_of_truncate_eq fun l => ?_) Q
  simp only [WittCoordinateLift.map, map_add, map_sum, map_mul]
  congr 1
  · exact truncate_eq_of_coeff_eq_2 fun j hj => by simp [WittVector.map_coeff, hC, hx l j hj]
  · refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    · exact truncate_eq_of_coeff_eq_2 fun j hj => by simp [WittVector.map_coeff, hC, hν l k j hj]
    · exact truncate_eq_of_coeff_eq_2 fun j hj => by
        rw [WittVector.map_coeff, universal_witt_coeff _ hj, universal_witt_coeff _ hj]; exact hX _

private theorem polynomial_hom_of_constants_and_variables {K S S' ι : Type} [Field K] [CommRing S] [Algebra K S] [CommRing S']
    [Algebra K S'] (F : (Pol_101 S fun _ : ι => m + 1) →ₐ[K] Pol_101 S' fun _ : ι => m + 1) (f : S → S')
    (hC : ∀ s, F (C s) = C (f s)) (hX : ∀ v, F (X v) = X v) {x : WittCoordinateLift p ι S} {x' : WittCoordinateLift p ι S'}
    (hx : ∀ l, ∀ j < m + 1, f ((x l).coeff j) = (x' l).coeff j) (Q : AnalyticCoordinateData K (m + 1) ι) :
    F (shift p m x Q) = shift p m x' Q := by
  unfold shift
  rw [map_coordinate_eval]
  refine DFunLike.congr_fun (ev_eq_of_truncate_eq fun l => ?_) Q
  simp only [WittCoordinateLift.map, Pi.add_apply, map_add]
  congr 1
  · exact truncate_eq_of_coeff_eq_2 fun j hj => by simp [WittVector.map_coeff, hC, hx l j hj]
  · exact truncate_eq_of_coeff_eq_2 fun j hj => by
      rw [WittVector.map_coeff, universal_witt_coeff _ hj, universal_witt_coeff _ hj]; exact hX _

private theorem fourier_coeff_translate {K S ι : Type} [Field K] [CommRing S] [Algebra K S] (x : WittCoordinateLift p ι S)
    (Q : AnalyticCoordinateData K (m + 1) ι) (I : Mat_100 fun _ : ι => m + 1) :
    (shift p m x Q).coeff I = ev K _ x (D p K I Q) := by
  have h := polynomial_hom_of_constants_and_variables (mapAlgHom (ev K (fun _ : ι => m + 1) x)) (ev K _ x)
    (fun s => by simp [mapAlgHom_apply]) (fun v => by simp [mapAlgHom_apply])
    (x := exists_universal_support_polynomial p _ K) (x' := x) (fun l j hj => by rw [universal_witt_coeff _ hj]; exact ev_variable (K := K) x _) Q
  rw [← h, derivation_eq_sum_pderiv_1, mapAlgHom_apply, coeff_map]
  rfl

omit [Fact p.Prime] in
private theorem sum_coordinate_weights_eq_weight {ι : Type} [Fintype ι] [DecidableEq ι] (a : Mat_100 fun _ : ι => m + 1) :
    ∑ l, exists_ring_maps_with_nilpotent_images p a l = Finsupp.weight (fun v : RelationTerm fun _ : ι => m + 1 => p ^ v.1.2) a := by
  simp only [exists_ring_maps_with_nilpotent_images, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Finset.mul_sum]
  simp

private theorem map_ne_zero_and_degree_eq {ι : Type} (a : Mat_100 fun _ : ι => m + 1) :
    finrank_adjoin_le_card_of_galois_labels p (1 : ι → ℝ) a =
      (Finsupp.weight (fun v : RelationTerm fun _ : ι => m + 1 => p ^ v.1.2) a : ℝ) / (p : ℝ) ^ m := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [finrank_adjoin_le_card_of_galois_labels, exists_monic_division_degree_bound, Finsupp.weight_apply, Finsupp.sum, Pi.one_apply, one_mul, smul_eq_mul,
    nsmul_eq_mul, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [pow_succ, pow_succ]
  field_simp

end Helpers

section IndexedCoordinateData
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {ι κ : Type} [DecidableEq κ] (k : κ)

private def project_relation_term (v : RelationTerm fun _ : ι × κ => m + 1) : RelationTerm fun _ : ι => m + 1 :=
  ⟨(v.1.1.1, v.1.2), v.2⟩

private def project_adjoint_span (b : Mat_100 fun _ : ι × κ => m + 1) : Mat_100 fun _ : ι => m + 1 :=
  Finsupp.mapDomain project_relation_term (b.filter fun v => v.1.1.2 = k)

private def transform_product_index (b : Mat_100 fun _ : ι × κ => m + 1) : Mat_100 fun _ : ι × κ => m + 1 :=
  b.filter fun v => ¬ v.1.1.2 = k

omit [Fact p.Prime] in
private theorem weight_transform_product_index (w : ℕ → ℕ) (b : Mat_100 fun _ : ι × κ => m + 1) :
    Finsupp.weight (fun v : RelationTerm fun _ : ι => m + 1 => w v.1.2) (project_adjoint_span k b) +
      Finsupp.weight (fun v : RelationTerm fun _ : ι × κ => m + 1 => w v.1.2) (transform_product_index k b) =
    Finsupp.weight (fun v : RelationTerm fun _ : ι × κ => m + 1 => w v.1.2) b := by
  have h1 : Finsupp.weight (fun v : RelationTerm fun _ : ι => m + 1 => w v.1.2) (project_adjoint_span k b) =
      Finsupp.weight (fun v : RelationTerm fun _ : ι × κ => m + 1 => w v.1.2)
        (b.filter fun v => v.1.1.2 = k) := by
    simp only [project_adjoint_span, Finsupp.weight_apply]
    rw [Finsupp.sum_mapDomain_index (by simp) (by intros; simp [add_mul])]
    rfl
  rw [h1, transform_product_index, ← map_add, Finsupp.filter_add_filter_not]

omit [Fact p.Prime] in
private theorem project_adjoint_span_single (v : RelationTerm fun _ : ι × κ => m + 1) (n : ℕ) :
    project_adjoint_span k (Finsupp.single v n) =
      if v.1.1.2 = k then Finsupp.single (project_relation_term v) n else 0 := by
  split_ifs with h
  · rw [project_adjoint_span, Finsupp.filter_single_of_pos
      (p := fun v : RelationTerm fun _ : ι × κ => m + 1 => v.1.1.2 = k) h, Finsupp.mapDomain_single]
  · rw [project_adjoint_span, Finsupp.filter_single_of_neg
      (p := fun v : RelationTerm fun _ : ι × κ => m + 1 => v.1.1.2 = k) h, Finsupp.mapDomain_zero]

omit [Fact p.Prime] in
private theorem transform_product_index_single (v : RelationTerm fun _ : ι × κ => m + 1) (n : ℕ) :
    transform_product_index k (Finsupp.single v n) = if v.1.1.2 = k then 0 else Finsupp.single v n := by
  split_ifs with h
  · exact Finsupp.filter_single_of_neg
      (p := fun v : RelationTerm fun _ : ι × κ => m + 1 => ¬ v.1.1.2 = k) (not_not.2 h)
  · exact Finsupp.filter_single_of_pos
      (p := fun v : RelationTerm fun _ : ι × κ => m + 1 => ¬ v.1.1.2 = k) h

omit [Fact p.Prime] in
private theorem project_adjoint_span_add (b b' : Mat_100 fun _ : ι × κ => m + 1) :
    project_adjoint_span k (b + b') = project_adjoint_span k b + project_adjoint_span k b' := by
  rw [project_adjoint_span, project_adjoint_span, project_adjoint_span, Finsupp.filter_add, Finsupp.mapDomain_add]

omit [Fact p.Prime] in
private theorem transform_product_index_add (b b' : Mat_100 fun _ : ι × κ => m + 1) :
    transform_product_index k (b + b') = transform_product_index k b + transform_product_index k b' :=
  Finsupp.filter_add

private theorem witt_lift_coeff_indicator {K S : Type} [Field K] [CommRing S] [Algebra K S]
    (z : WittCoordinateLift p (ι × κ) (Pol_101 (Pol_101 S fun _ : ι × κ => m + 1) fun _ : ι => m + 1))
    (hz : ∀ v : RelationTerm fun _ : ι × κ => m + 1, (z v.1.1).coeff v.1.2 =
      if v.1.1.2 = k then X (project_relation_term v) else C (X v))
    (b : Mat_100 fun _ : ι × κ => m + 1) (c : K) :
    ev K _ z (monomial b c) =
      monomial (project_adjoint_span k b) (monomial (transform_product_index k b) (algebraMap K S c)) := by
  have height_bound_prod : b.prod (fun v n => ((z v.1.1).coeff v.1.2) ^ n) =
      monomial (project_adjoint_span k b) (monomial (transform_product_index k b) (1 : S)) := by
    induction b using Finsupp.induction with
    | zero =>
      simp only [Finsupp.prod_zero_index, project_adjoint_span, transform_product_index, Finsupp.filter_zero,
        Finsupp.mapDomain_zero, ← C_apply, map_one]
    | single_add v n b wed_100 hn ih =>
      rw [Finsupp.prod_add_index' (by simp) (by intros; rw [pow_add]),
        Finsupp.prod_single_index (by simp), ih, hz, project_adjoint_span_add, transform_product_index_add,
        project_adjoint_span_single, transform_product_index_single]
      by_cases h : v.1.1.2 = k
      · simp only [h, ↓reduceIte]
        rw [X_pow_eq_monomial, monomial_mul_monomial, zero_add,
          one_mul]
      · simp only [h, ↓reduceIte]
        rw [← C_pow, X_pow_eq_monomial, C_mul_monomial,
          monomial_mul_monomial, zero_add, one_mul]
  simp only [ev, aeval_monomial]
  rw [height_bound_prod, MvPolynomial.algebraMap_apply, MvPolynomial.algebraMap_apply, C_mul_monomial,
    C_mul_monomial, mul_one]

end IndexedCoordinateData

section analytic_regularity_hypothesis_2
variable {S σ τ α β : Type} [CommRing S]

omit [CommRing S] in
private theorem mem_polynomial_submodule_iff_coeff {K : Type} [Field K] [CommRing S] [Algebra K S] {𝔅 : Submodule K S}
    {f : MvPolynomial σ S} : f ∈ coefficient_submodule 𝔅 ↔ ∀ b, f.coeff b ∈ 𝔅 :=
  Iff.rfl

private theorem nested_monomial_sum_expansion (T : Finset α) (U : α → Finset β)
    (g : α → β → σ →₀ ℕ) (h : α → β → τ →₀ ℕ) (r : α → β → S) {a : σ →₀ ℕ} {b : τ →₀ ℕ}
    (eva_108 : ((∑ i ∈ T, ∑ j ∈ U i, monomial (g i j) (monomial (h i j) (r i j)) :
      MvPolynomial σ (MvPolynomial τ S)).coeff a).coeff b ≠ 0) :
    ∃ i ∈ T, ∃ j ∈ U i, g i j = a ∧ h i j = b ∧ r i j ≠ 0 := by
  by_contra hc
  push_neg at hc
  apply eva_108
  simp only [coeff_sum]
  refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj => ?_
  classical
  rw [coeff_monomial]
  split_ifs with h1
  · rw [coeff_monomial]
    split_ifs with h2
    · exact hc i hi j hj h1 h2
    · rfl
  · simp

private theorem exists_term_not_mem_of_coeff_not_mem {K : Type} [Field K] [Algebra K S]
    (𝔅 : Submodule K S) (T : Finset α) (U : α → Finset β) (g : α → β → σ →₀ ℕ)
    (h : α → β → τ →₀ ℕ) (r : α → β → S) {a : σ →₀ ℕ}
    (hn : (∑ i ∈ T, ∑ j ∈ U i, monomial (g i j) (monomial (h i j) (r i j)) :
      MvPolynomial σ (MvPolynomial τ S)).coeff a ∉ coefficient_submodule 𝔅) :
    ∃ i ∈ T, ∃ j ∈ U i, g i j = a ∧ r i j ∉ 𝔅 := by
  by_contra hc
  push_neg at hc
  apply hn
  rw [coeff_sum]
  refine Submodule.sum_mem _ fun i hi => ?_
  rw [coeff_sum]
  refine Submodule.sum_mem _ fun j hj => ?_
  rw [mem_polynomial_submodule_iff_coeff]
  intro b
  classical
  rw [coeff_monomial]
  split_ifs with h1
  · rw [coeff_monomial]
    split_ifs with h2
    · exact hc i hi j hj h1
    · exact 𝔅.zero_mem
  · simpa using 𝔅.zero_mem

end analytic_regularity_hypothesis_2

section DifferentialCoordinateSystem
variable {p : ℕ} [Fact p.Prime] {m : ℕ}

private theorem shift_support_weight_bound {K S ι : Type} [Field K] [CommRing S] [Algebra K S]
    [Fintype ι] {d : ℕ} {Q : AnalyticCoordinateData K (m + 1) ι} (hQ : Q ∈ weight_filtration_1 p _ K 1 d) (x : WittCoordinateLift p ι S)
    {I : Mat_100 fun _ : ι => m + 1} (h : (shift p m x Q).coeff I ≠ 0) :
    Finsupp.weight (fun v : RelationTerm fun _ : ι => m + 1 => p ^ v.1.2) I ≤ d * p ^ m := by
  classical
  rw [fourier_coeff_translate] at h
  have hD : D p K I Q ≠ 0 := fun h0 => h (by rw [h0, map_zero])
  obtain ⟨a, ha⟩ := ne_zero_iff.1 hD
  obtain ⟨b, hb, hlo_166⟩ := exists_support_of_derivative_support (mem_support_iff.2 ha)
  have exists_weighted_homogeneous_monic_relation := mem_iff_support_weight_le.1 hQ b hb
  have hp : (0 : ℝ) < (p : ℝ) ^ m := by
    have : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    positivity
  rw [map_ne_zero_and_degree_eq, div_le_iff₀ hp] at exists_weighted_homogeneous_monic_relation
  have h1 : Finsupp.weight (fun v : RelationTerm fun _ : ι => m + 1 => p ^ v.1.2) I ≤
      Finsupp.weight (fun v : RelationTerm fun _ : ι => m + 1 => p ^ v.1.2) b := by
    rw [← sum_coordinate_weights_eq_weight, ← sum_coordinate_weights_eq_weight, hlo_166]
    exact Finset.sum_le_sum fun l _ => by rw [Pi.add_apply]; exact Nat.le_add_left _ _
  have h2 : Finsupp.weight (fun v : RelationTerm fun _ : ι => m + 1 => p ^ v.1.2) b ≤ d * p ^ m := by
    exact_mod_cast exists_weighted_homogeneous_monic_relation
  exact h1.trans h2

variable {K S ι κ : Type} [Field K] [CommRing S] [Algebra K S] [Fintype κ] [DecidableEq κ]

private theorem witt_column_transform_coeff {R : Type} [CommRing R] (k : κ)
    (ν : Matrix ι κ (WittVector p R)) (l : ι) {j : ℕ} (hj : j < m + 1) :
    (witt_column_transform p m 0 k ν l k).coeff j = X (⟨(l, j), hj⟩ : RelationTerm fun _ : ι => m + 1) := by
  simp only [witt_column_transform, ↓reduceIte, Pi.zero_apply, Nat.cast_zero, zero_add]
  exact universal_witt_coeff l hj

private theorem witt_coordinate_map_coeff (Q : AnalyticCoordinateData K (m + 1) ι) (x : WittCoordinateLift p ι S) (I : Mat_100 fun _ : κ => m + 1)
    (k : κ) (ν : Matrix ι κ (WittVector p S)) :
    (map_of_equiv_add_smul p m x ν Q).coeff I = ev S _ (fun l => ν l k)
      (((map_of_equiv_add_smul p m (WittCoordinateLift.map C (WittCoordinateLift.map C x)) (witt_column_transform p m 0 k (universal_witt_matrix p m S ι κ))
        Q).coeff I).map (ev S _ fun q : ι × κ => ν q.1 q.2).toRingHom) := by
  set φ := ev S (fun _ : ι × κ => m + 1) (fun q : ι × κ => ν q.1 q.2) with hφ
  set ψ := ev S (fun _ : ι => m + 1) (fun l => ν l k) with hψ
  set ν₁ : Matrix ι κ (WittVector p (Pol_101 S fun _ : ι => m + 1)) :=
    fun l k' => if k' = k then exists_universal_support_polynomial p _ S l else WittVector.map C (ν l k') with hν₁
  have hx1 : ∀ l, ∀ j < m + 1, mapAlgHom (φ.restrictScalars K)
      ((WittCoordinateLift.map (C : (Pol_101 S fun _ : ι × κ => m + 1) →+*
          Pol_101 (Pol_101 S fun _ : ι × κ => m + 1) fun _ : ι => m + 1)
        (WittCoordinateLift.map (C : S →+* Pol_101 S fun _ : ι × κ => m + 1) x) l).coeff j) =
      (WittCoordinateLift.map (C : S →+* Pol_101 S fun _ : ι => m + 1) x l).coeff j := by
    intro l j hj
    simp [WittCoordinateLift.map, WittVector.map_coeff, mapAlgHom_apply, hφ, ev_const]
  have h_loc_14326 : ∀ l k', ∀ j < m + 1, mapAlgHom (φ.restrictScalars K)
      ((witt_column_transform p m 0 k (universal_witt_matrix p m S ι κ) l k').coeff j) = (ν₁ l k').coeff j := by
    intro l k' j hj
    by_cases h : k' = k
    · subst h
      have e : ν₁ l k' = exists_universal_support_polynomial p _ S l := by simp [hν₁]
      rw [witt_column_transform_coeff _ _ l hj, e, universal_witt_coeff _ hj]
      exact MvPolynomial.map_X _ _
    · simp only [witt_column_transform, universal_witt_matrix, hν₁, h, ↓reduceIte, WittVector.map_coeff,
        universal_witt_coeff _ hj]
      refine (MvPolynomial.map_C _ _).trans (congrArg C ?_)
      exact ev_variable (K := S) (fun q : ι × κ => ν q.1 q.2) _
  have h1 := polynomial_atlas_map_compatibility (mapAlgHom (mapAlgHom (φ.restrictScalars K)))
    (mapAlgHom (φ.restrictScalars K)) (fun s => by simp [mapAlgHom_apply])
    (fun v => by simp [mapAlgHom_apply]) hx1 h_loc_14326 Q
  have hx2 : ∀ l, ∀ j < m + 1, (ψ.restrictScalars K) ((WittCoordinateLift.map C x l).coeff j) = (x l).coeff j := by
    intro l j hj
    simp [WittCoordinateLift.map, WittVector.map_coeff, hψ, ev_const]
  have h_le_6071 : ∀ l k', ∀ j < m + 1, (ψ.restrictScalars K) ((ν₁ l k').coeff j) = (ν l k').coeff j := by
    intro l k' j hj
    by_cases h : k' = k
    · subst h
      simp only [hν₁, ↓reduceIte, universal_witt_coeff _ hj, AlgHom.coe_restrictScalars', hψ]
      exact ev_variable (K := S) (fun l => ν l k') _
    · simp [hν₁, h, WittVector.map_coeff, hψ, ev_const]
  have h2 := polynomial_atlas_map_compatibility (mapAlgHom (ψ.restrictScalars K)) (ψ.restrictScalars K)
    (fun s => by simp [mapAlgHom_apply]) (fun v => by simp [mapAlgHom_apply]) hx2 h_le_6071 Q
  have e1 : ((map_of_equiv_add_smul p m (WittCoordinateLift.map C (WittCoordinateLift.map C x)) (witt_column_transform p m 0 k (universal_witt_matrix p m S ι κ))
      Q).coeff I).map φ.toRingHom = (map_of_equiv_add_smul p m (WittCoordinateLift.map C x) ν₁ Q).coeff I := by
    rw [← h1, mapAlgHom_apply, coeff_map]
    rfl
  have e2 : ψ ((map_of_equiv_add_smul p m (WittCoordinateLift.map C x) ν₁ Q).coeff I) = (map_of_equiv_add_smul p m x ν Q).coeff I := by
    rw [← h2, mapAlgHom_apply, coeff_map]
    rfl
  rw [e1, e2]

end DifferentialCoordinateSystem

section Top
variable {p : ℕ} [Fact p.Prime] {m : ℕ}

omit [Fact p.Prime] in
private theorem weight_eq_of_fibre_sums {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] {b : Mat_100 fun _ : ι × κ => m + 1} {I' : Mat_100 fun _ : ι => m + 1}
    (h : ∀ i, ∑ k, exists_ring_maps_with_nilpotent_images p b (i, k) = exists_ring_maps_with_nilpotent_images p I' i) :
    Finsupp.weight (fun v : RelationTerm fun _ : ι × κ => m + 1 => p ^ v.1.2) b =
      Finsupp.weight (fun v : RelationTerm fun _ : ι => m + 1 => p ^ v.1.2) I' := by
  rw [← sum_coordinate_weights_eq_weight, ← sum_coordinate_weights_eq_weight, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ => h i

theorem witt_polynomial_support_bound : witt_support_weight_bounds := by
  intro h_loc_6968 p _ m Γ θ d K S ι κ _ _ _ _ _ _ _ Q x 𝔅 I k hΓ hQ h_le_2504 hI
  classical
  set x' : WittCoordinateLift p ι (Pol_101 (Pol_101 S fun _ : ι × κ => m + 1) fun _ : ι => m + 1) :=
    WittCoordinateLift.map C (WittCoordinateLift.map C x) with hx'
  refine ⟨(map_of_equiv_add_smul p m x' (witt_column_transform p m 0 k (universal_witt_matrix p m S ι κ)) Q).coeff I,
    fun ν => witt_coordinate_map_coeff Q x I k ν, fun b => ?_, ?_⟩
  · set f := ev (Pol_101 S fun _ : ι × κ => m + 1) (fun _ : ι => m + 1) (fun l =>
      ((b l : ℕ) : WittVector p (Pol_101 (Pol_101 S fun _ : ι × κ => m + 1) fun _ : ι => m + 1)) +
        exists_universal_support_polynomial p _ _ l) with hf
    have hx : ∀ l, ∀ j < m + 1, (f.restrictScalars K) ((x' l).coeff j) = (x' l).coeff j := by
      intro l j hj
      simp [hx', WittCoordinateLift.map, WittVector.map_coeff, hf, ev_const]
    have hν : ∀ l k', ∀ j < m + 1,
        (f.restrictScalars K) ((witt_column_transform p m 0 k (universal_witt_matrix p m S ι κ) l k').coeff j) =
          (witt_column_transform p m b k (universal_witt_matrix p m S ι κ) l k').coeff j := by
      intro l k' j hj
      by_cases h : k' = k
      · subst h
        rw [witt_column_transform_coeff _ _ l hj, AlgHom.coe_restrictScalars', hf]
        refine (MvPolynomial.aeval_X _ _).trans ?_
        simp [witt_column_transform]
      · simp [witt_column_transform, h, WittVector.map_coeff, hf, ev_const]
    have h := polynomial_atlas_map_compatibility (mapAlgHom (f.restrictScalars K)) (f.restrictScalars K)
      (fun s => by simp [mapAlgHom_apply]) (fun v => by simp [mapAlgHom_apply]) hx hν Q
    rw [← h, mapAlgHom_apply, coeff_map]
    rfl
  obtain ⟨M, hM, h_arg_7549⟩ := h_loc_6968 p m Γ K ι κ hΓ
  have hsum : (map_of_equiv_add_smul p m x' (witt_column_transform p m 0 k (universal_witt_matrix p m S ι κ)) Q).coeff I =
      ∑ I' ∈ (shift p m x' Q).support, ∑ b ∈ (M I' I).support,
        monomial (project_adjoint_span k b) (monomial (transform_product_index k b)
          ((shift p m x Q).coeff I' * algebraMap K S ((M I' I).coeff b))) := by
    have h_loc_20222 : ∀ I', (shift p m x' Q).coeff I' = C (C ((shift p m x Q).coeff I')) := by
      intro I'
      have h := polynomial_hom_of_constants_and_variables (mapAlgHom (IsScalarTower.toAlgHom K S
          (Pol_101 (Pol_101 S fun _ : ι × κ => m + 1) fun _ : ι => m + 1)))
        (IsScalarTower.toAlgHom K S _) (fun s => by simp [mapAlgHom_apply])
        (fun v => by simp [mapAlgHom_apply]) (x := x) (x' := x')
        (fun l j hj => by simp [hx', WittCoordinateLift.map, WittVector.map_coeff, MvPolynomial.algebraMap_apply]) Q
      rw [← h, mapAlgHom_apply, coeff_map]
      simp [MvPolynomial.algebraMap_apply]
    have hz : ∀ v : RelationTerm fun _ : ι × κ => m + 1,
        ((fun q : ι × κ => witt_column_transform p m 0 k (universal_witt_matrix p m S ι κ) q.1 q.2) v.1.1).coeff
          v.1.2 = if v.1.1.2 = k then X (project_relation_term v) else C (X v) := by
      intro v
      by_cases h : v.1.1.2 = k
      · rw [if_pos h]
        dsimp only
        rw [h, witt_column_transform_coeff _ _ _ v.2]
        rfl
      · rw [if_neg h]
        simp only [witt_column_transform, h, ↓reduceIte, universal_witt_matrix, WittVector.map_coeff, universal_witt_coeff _ v.2]
        rfl
    rw [(h_arg_7549 _ (witt_column_transform p m 0 k (universal_witt_matrix p m S ι κ)) I).2 x' Q]
    refine Finset.sum_congr rfl fun I' _ => ?_
    rw [h_loc_20222 I']
    conv_lhs => rw [(M I' I).as_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [witt_lift_coeff_indicator k _ hz b, C_mul_monomial, C_mul_monomial]
  refine ⟨fun γ hγ => ?_, fun γ β eva_108 => ?_⟩
  · rw [hsum] at hγ
    obtain ⟨I', -, b, hb, rfl, hr⟩ := exists_term_not_mem_of_coeff_not_mem 𝔅 _ _ _ _ _ hγ
    have hs : (shift p m x Q).coeff I' ∉ 𝔅 := fun h => hr (by
      rw [mul_comm, ← Algebra.smul_def]; exact 𝔅.smul_mem _ h)
    have hs0 : (shift p m x Q).coeff I' ≠ 0 := fun h => hs (h ▸ 𝔅.zero_mem)
    have hidx : θ * p ^ m ≤ index p m Γ I' := by
      by_contra hlt; exact hs (h_le_2504 I' (not_le.1 hlt))
    obtain ⟨height_bihomogeneous_le, -, h_loc_17654⟩ := hM I' I b hb
    have h1 := weight_transform_product_index k (fun j => j * p ^ j) b
    have h2 := weight_transform_product_index k (fun j => p ^ j) b
    have h3 := weight_eq_of_fibre_sums height_bihomogeneous_le
    have h4 := shift_support_weight_bound hQ x hs0
    beta_reduce at h1 h2
    constructor
    · have : (θ + 1) * p ^ m = θ * p ^ m + p ^ m := by ring
      omega
    · omega
  · rw [hsum] at eva_108
    obtain ⟨I', -, b, hb, rfl, rfl, hr⟩ := nested_monomial_sum_expansion _ _ _ _ _ eva_108
    have hs0 : (shift p m x Q).coeff I' ≠ 0 := left_ne_zero_of_mul hr
    obtain ⟨height_bihomogeneous_le, -, -⟩ := hM I' I b hb
    have h2 := weight_transform_product_index k (fun j => p ^ j) b
    have h3 := weight_eq_of_fibre_sums height_bihomogeneous_le
    have h4 := shift_support_weight_bound hQ x hs0
    beta_reduce at h2
    have hp : (0 : ℝ) < (p : ℝ) ^ m := by
      have : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
      positivity
    rw [map_ne_zero_and_degree_eq, map_ne_zero_and_degree_eq, ← add_div, div_le_iff₀ hp]
    exact_mod_cast (h2.trans h3).le.trans h4

end Top

end w_arith.FixedDegree_1
