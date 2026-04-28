import Mathlib
set_option pp.numericTypes true
set_option pp.funBinderTypes true
set_option maxHeartbeats 0
set_option pp.showLetValues true
abbrev b : ℕ → ℤ
| 0 => 0
| n + 1 => 2 * (b n) ^ 2 + b n + 1

theorem putnam_2025_a6 (k : ℕ) (hk : 1 ≤ k) :
    (2 ^ (2 * k + 2) : ℤ) ∣ (b (2 ^ (k + 1)) -  2 * b (2 ^ k)) ∧
    ¬((2 ^ (2 * k + 3) : ℤ) ∣ (b (2 ^ (k + 1)) -  2 * b (2 ^ k))) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have dvd_mul_lemma : ∀ (A B C D M : ℤ), M ∣ A - B → M ∣ C - D → M ∣ A * C - B * D := by
    intro A B C D M h1 h2
    rcases h1 with ⟨k1, hk1⟩
    rcases h2 with ⟨k2, hk2⟩
    use k1 * C + B * k2
    calc A * C - B * D = (A - B) * C + B * (C - D) := by ring
      _ = (M * k1) * C + B * (C - D) := by rw [hk1]
      _ = (M * k1) * C + B * (M * k2) := by rw [hk2]
      _ = M * (k1 * C + B * k2) := by ring
  have lemma1 : ∀ n j : ℕ, b (n + j) - b j = b n * ∏ i ∈ Finset.range j, (1 + 2 * b (n + i) + 2 * b i) := by
    intro n j
    induction j with
    | zero =>
      have h1 : n + 0 = n := rfl
      have h2 : b 0 = 0 := rfl
      have h3 : (∏ i ∈ Finset.range 0, (1 + 2 * b (n + i) + 2 * b i)) = 1 := rfl
      rw [h1, h2, h3]
      ring
    | succ j ih =>
      have hj : n + (j + 1) = n + j + 1 := by omega
      have hprod : (∏ i ∈ Finset.range (j + 1), (1 + 2 * b (n + i) + 2 * b i)) = (∏ i ∈ Finset.range j, (1 + 2 * b (n + i) + 2 * b i)) * (1 + 2 * b (n + j) + 2 * b j) := Finset.prod_range_succ (fun i => 1 + 2 * b (n + i) + 2 * b i) j
      rw [hj, hprod]
      have h_b_succ : b (n + j + 1) = 2 * (b (n + j))^2 + b (n + j) + 1 := rfl
      have h_b_j_succ : b (j + 1) = 2 * (b j)^2 + b j + 1 := rfl
      rw [h_b_succ, h_b_j_succ]
      calc 2 * (b (n + j))^2 + b (n + j) + 1 - (2 * (b j)^2 + b j + 1)
        = (b (n + j) - b j) * (1 + 2 * b (n + j) + 2 * b j) := by ring
        _ = (b n * ∏ i ∈ Finset.range j, (1 + 2 * b (n + i) + 2 * b i)) * (1 + 2 * b (n + j) + 2 * b j) := by rw [ih]
        _ = b n * ((∏ i ∈ Finset.range j, (1 + 2 * b (n + i) + 2 * b i)) * (1 + 2 * b (n + j) + 2 * b j)) := by ring
  have lemma2 : ∀ n j M, M ∣ 2 * b n → M ∣ (∏ i ∈ Finset.range j, (1 + 2 * b (n + i) + 2 * b i)) - (∏ i ∈ Finset.range j, (1 + 4 * b i)) := by
    intro n j M hM
    induction j with
    | zero =>
      have eq1 : (∏ i ∈ Finset.range 0, (1 + 2 * b (n + i) + 2 * b i)) = 1 := rfl
      have eq2 : (∏ i ∈ Finset.range 0, (1 + 4 * b i)) = 1 := rfl
      rw [eq1, eq2, sub_self]
      exact dvd_zero M
    | succ j ih =>
      have hp := Finset.prod_range_succ (fun i => 1 + 2 * b (n + i) + 2 * b i) j
      have hs := Finset.prod_range_succ (fun i => 1 + 4 * b i) j
      rw [hp, hs]
      have h1 := lemma1 n j
      have hd : (1 + 2 * b (n + j) + 2 * b j) - (1 + 4 * b j) = (2 * b n) * (∏ i ∈ Finset.range j, (1 + 2 * b (n + i) + 2 * b i)) := by
        calc (1 + 2 * b (n + j) + 2 * b j) - (1 + 4 * b j) = 2 * (b (n + j) - b j) := by ring
          _ = 2 * (b n * ∏ i ∈ Finset.range j, (1 + 2 * b (n + i) + 2 * b i)) := by rw [h1]
          _ = (2 * b n) * ∏ i ∈ Finset.range j, (1 + 2 * b (n + i) + 2 * b i) := by ring
      have hmod : M ∣ (1 + 2 * b (n + j) + 2 * b j) - (1 + 4 * b j) := by
        have hd1 : M ∣ (2 * b n) * ∏ i ∈ Finset.range j, (1 + 2 * b (n + i) + 2 * b i) := dvd_mul_of_dvd_left hM _
        rw [← hd] at hd1
        exact hd1
      exact dvd_mul_lemma _ _ _ _ M ih hmod
  have lemma3 : ∀ n j, (∏ i ∈ Finset.range (n + j), (1 + 4 * b i)) = (∏ i ∈ Finset.range n, (1 + 4 * b i)) * (∏ i ∈ Finset.range j, (1 + 4 * b (n + i))) := by
    intro n j
    induction j with
    | zero =>
      have eq : n + 0 = n := rfl
      have eq2 : (∏ i ∈ Finset.range 0, (1 + 4 * b (n + i))) = 1 := rfl
      rw [eq, eq2]
      ring
    | succ j ih =>
      have h_nj : n + (j + 1) = n + j + 1 := by omega
      have hp1 : (∏ i ∈ Finset.range (n + j + 1), (1 + 4 * b i)) = (∏ i ∈ Finset.range (n + j), (1 + 4 * b i)) * (1 + 4 * b (n + j)) := Finset.prod_range_succ (fun i => 1 + 4 * b i) (n + j)
      have hp2 : (∏ i ∈ Finset.range (j + 1), (1 + 4 * b (n + i))) = (∏ i ∈ Finset.range j, (1 + 4 * b (n + i))) * (1 + 4 * b (n + j)) := Finset.prod_range_succ (fun i => 1 + 4 * b (n + i)) j
      rw [h_nj]
      calc (∏ i ∈ Finset.range (n + j + 1), (1 + 4 * b i)) = (∏ i ∈ Finset.range (n + j), (1 + 4 * b i)) * (1 + 4 * b (n + j)) := hp1
        _ = (∏ i ∈ Finset.range n, (1 + 4 * b i)) * (∏ i ∈ Finset.range j, (1 + 4 * b (n + i))) * (1 + 4 * b (n + j)) := by rw [ih]
        _ = (∏ i ∈ Finset.range n, (1 + 4 * b i)) * ((∏ i ∈ Finset.range j, (1 + 4 * b (n + i))) * (1 + 4 * b (n + j))) := by ring
        _ = (∏ i ∈ Finset.range n, (1 + 4 * b i)) * (∏ i ∈ Finset.range (j + 1), (1 + 4 * b (n + i))) := by rw [←hp2]
  have lemma4 : ∀ n j M, M ∣ 4 * b n → M ∣ (∏ i ∈ Finset.range j, (1 + 4 * b (n + i))) - (∏ i ∈ Finset.range j, (1 + 4 * b i)) := by
    intro n j M hM
    induction j with
    | zero =>
      have eq1 : (∏ i ∈ Finset.range 0, (1 + 4 * b (n + i))) = 1 := rfl
      have eq2 : (∏ i ∈ Finset.range 0, (1 + 4 * b i)) = 1 := rfl
      rw [eq1, eq2, sub_self]
      exact dvd_zero M
    | succ j ih =>
      have hp := Finset.prod_range_succ (fun i => 1 + 4 * b (n + i)) j
      have hs := Finset.prod_range_succ (fun i => 1 + 4 * b i) j
      rw [hp, hs]
      have h1 := lemma1 n j
      have hd : (1 + 4 * b (n + j)) - (1 + 4 * b j) = (4 * b n) * (∏ i ∈ Finset.range j, (1 + 2 * b (n + i) + 2 * b i)) := by
        calc (1 + 4 * b (n + j)) - (1 + 4 * b j) = 4 * (b (n + j) - b j) := by ring
          _ = 4 * (b n * ∏ i ∈ Finset.range j, (1 + 2 * b (n + i) + 2 * b i)) := by rw [h1]
          _ = (4 * b n) * ∏ i ∈ Finset.range j, (1 + 2 * b (n + i) + 2 * b i) := by ring
      have hmod : M ∣ (1 + 4 * b (n + j)) - (1 + 4 * b j) := by
        have hd1 : M ∣ (4 * b n) * ∏ i ∈ Finset.range j, (1 + 2 * b (n + i) + 2 * b i) := dvd_mul_of_dvd_left hM _
        rw [← hd] at hd1
        exact hd1
      exact dvd_mul_lemma _ _ _ _ M ih hmod
  have joint_ih : ∀ i : ℕ,
      (∃ X : ℤ, b (2^(i+1)) = (2:ℤ)^(i+2) + X * (2:ℤ)^(i+3)) ∧
      (∃ Y : ℤ, (∏ k ∈ Finset.range (2^(i+1)), (1 + 4 * b k)) = 1 + (2:ℤ)^(i+2) + Y * (2:ℤ)^(i+3)) := by
    intro i
    induction i with
    | zero =>
      exact ⟨⟨0, rfl⟩, ⟨0, rfl⟩⟩
    | succ i ih =>
      rcases ih with ⟨⟨X, hX⟩, ⟨Y, hY⟩⟩
      have hb_dvd : ((2:ℤ)^(i+3)) ∣ 2 * b (2^(i+1)) := by
        use 1 + 2 * X
        have eq_i3 : (2:ℤ)^(i+3) = (2:ℤ)^(i+2) * 2 := by
          have e : i+3 = i+2+1 := by omega
          calc (2:ℤ)^(i+3) = (2:ℤ)^(i+2+1) := by rw [e]
            _ = (2:ℤ)^(i+2) * 2 := by rw [pow_succ]
        calc 2 * b (2^(i+1)) = 2 * ((2:ℤ)^(i+2) + X * (2:ℤ)^(i+3)) := by rw [hX]
          _ = (2:ℤ)^(i+2) * 2 + 2 * X * (2:ℤ)^(i+3) := by ring
          _ = (2:ℤ)^(i+3) + 2 * X * (2:ℤ)^(i+3) := by rw [←eq_i3]
          _ = (2:ℤ)^(i+3) * (1 + 2 * X) := by ring
      rcases lemma2 (2^(i+1)) (2^(i+1)) ((2:ℤ)^(i+3)) hb_dvd with ⟨Z, hZ⟩
      have eqP_eval : (∏ j ∈ Finset.range (2^(i+1)), (1 + 2 * b (2^(i+1) + j) + 2 * b j)) = 1 + (2:ℤ)^(i+2) + (Y + Z) * (2:ℤ)^(i+3) := by
        calc (∏ j ∈ Finset.range (2^(i+1)), (1 + 2 * b (2^(i+1) + j) + 2 * b j)) = (∏ j ∈ Finset.range (2^(i+1)), (1 + 4 * b j)) + Z * (2:ℤ)^(i+3) := by linarith [hZ]
          _ = 1 + (2:ℤ)^(i+2) + Y * (2:ℤ)^(i+3) + Z * (2:ℤ)^(i+3) := by rw [hY]
          _ = 1 + (2:ℤ)^(i+2) + (Y + Z) * (2:ℤ)^(i+3) := by ring
      have hw : 2^(i+1) + 2^(i+1) = 2^(i+2) := by
        have eq : 2^(i+1) + 2^(i+1) = 2^(i+1) * 2 := by ring
        have e_pow : i + 2 = i + 1 + 1 := by omega
        calc 2^(i+1) + 2^(i+1) = 2^(i+1) * 2 := eq
          _ = 2^(i+1+1) := (pow_succ 2 (i+1)).symm
          _ = 2^(i+2) := by rw [←e_pow]
      have h_b_step : b (2^(i+2)) = (2:ℤ)^(i+3) + ((2:ℤ)^i + 2 * (2:ℤ)^i * (Y + Z) + X + 2 * X * (2:ℤ)^i + 4 * X * (Y + Z) * (2:ℤ)^i) * (2:ℤ)^(i+4) := by
        have l1 := lemma1 (2^(i+1)) (2^(i+1))
        have sub_eq : b (2^(i+1) + 2^(i+1)) = b (2^(i+1)) * (1 + ∏ j ∈ Finset.range (2^(i+1)), (1 + 2 * b (2^(i+1) + j) + 2 * b j)) := by
          calc b (2^(i+1) + 2^(i+1)) = (b (2^(i+1) + 2^(i+1)) - b (2^(i+1))) + b (2^(i+1)) := by ring
            _ = b (2^(i+1)) * (∏ j ∈ Finset.range (2^(i+1)), (1 + 2 * b (2^(i+1) + j) + 2 * b j)) + b (2^(i+1)) := by rw [l1]
            _ = b (2^(i+1)) * (1 + ∏ j ∈ Finset.range (2^(i+1)), (1 + 2 * b (2^(i+1) + j) + 2 * b j)) := by ring
        have h2 : (2:ℤ)^(i+2) = (2:ℤ)^i * 4 := by
          calc (2:ℤ)^(i+2) = (2:ℤ)^i * (2:ℤ)^2 := by rw [pow_add]
            _ = (2:ℤ)^i * 4 := by norm_num
        have h3 : (2:ℤ)^(i+3) = (2:ℤ)^i * 8 := by
          calc (2:ℤ)^(i+3) = (2:ℤ)^i * (2:ℤ)^3 := by rw [pow_add]
            _ = (2:ℤ)^i * 8 := by norm_num
        have h4 : (2:ℤ)^(i+4) = (2:ℤ)^i * 16 := by
          calc (2:ℤ)^(i+4) = (2:ℤ)^i * (2:ℤ)^4 := by rw [pow_add]
            _ = (2:ℤ)^i * 16 := by norm_num
        calc b (2^(i+2)) = b (2^(i+1) + 2^(i+1)) := by rw [←hw]
          _ = b (2^(i+1)) * (1 + ∏ j ∈ Finset.range (2^(i+1)), (1 + 2 * b (2^(i+1) + j) + 2 * b j)) := by rw [sub_eq]
          _ = ((2:ℤ)^(i+2) + X * (2:ℤ)^(i+3)) * (1 + (1 + (2:ℤ)^(i+2) + (Y + Z) * (2:ℤ)^(i+3))) := by rw [hX, eqP_eval]
          _ = ((2:ℤ)^i * 4 + X * ((2:ℤ)^i * 8)) * (2 + (2:ℤ)^i * 4 + (Y + Z) * ((2:ℤ)^i * 8)) := by rw [h2, h3]; ring
          _ = (2:ℤ)^i * 8 + ((2:ℤ)^i + 2 * (2:ℤ)^i * (Y + Z) + X + 2 * X * (2:ℤ)^i + 4 * X * (Y + Z) * (2:ℤ)^i) * ((2:ℤ)^i * 16) := by ring
          _ = (2:ℤ)^(i+3) + ((2:ℤ)^i + 2 * (2:ℤ)^i * (Y + Z) + X + 2 * X * (2:ℤ)^i + 4 * X * (Y + Z) * (2:ℤ)^i) * (2:ℤ)^(i+4) := by rw [←h3, ←h4]
      have hS_dvd : ((2:ℤ)^(i+4)) ∣ 4 * b (2^(i+1)) := by
        use 1 + 2 * X
        have eq_i4' : (2:ℤ)^(i+4) = (2:ℤ)^(i+2) * 4 := by
          have e : i+4 = i+2+2 := by omega
          calc (2:ℤ)^(i+4) = (2:ℤ)^(i+2+2) := by rw [e]
            _ = (2:ℤ)^(i+2) * (2:ℤ)^2 := by rw [pow_add]
            _ = (2:ℤ)^(i+2) * 4 := by norm_num
        have eq_i4_3 : (2:ℤ)^(i+4) = (2:ℤ)^(i+3) * 2 := by
          have e : i+4 = i+3+1 := by omega
          calc (2:ℤ)^(i+4) = (2:ℤ)^(i+3+1) := by rw [e]
            _ = (2:ℤ)^(i+3) * 2 := by rw [pow_succ]
        calc 4 * b (2^(i+1)) = 4 * ((2:ℤ)^(i+2) + X * (2:ℤ)^(i+3)) := by rw [hX]
          _ = (2:ℤ)^(i+2) * 4 + 4 * X * (2:ℤ)^(i+3) := by ring
          _ = (2:ℤ)^(i+4) + 2 * X * ((2:ℤ)^(i+3) * 2) := by rw [←eq_i4'] ; ring
          _ = (2:ℤ)^(i+4) + 2 * X * (2:ℤ)^(i+4) := by rw [←eq_i4_3]
          _ = (2:ℤ)^(i+4) * (1 + 2 * X) := by ring
      rcases lemma4 (2^(i+1)) (2^(i+1)) ((2:ℤ)^(i+4)) hS_dvd with ⟨V, hV⟩
      have eqS_from : (∏ j ∈ Finset.range (2^(i+1)), (1 + 4 * b (2^(i+1) + j))) = 1 + (2:ℤ)^(i+2) + Y * (2:ℤ)^(i+3) + V * (2:ℤ)^(i+4) := by
        calc (∏ j ∈ Finset.range (2^(i+1)), (1 + 4 * b (2^(i+1) + j))) = (∏ j ∈ Finset.range (2^(i+1)), (1 + 4 * b j)) + V * (2:ℤ)^(i+4) := by linarith [hV]
          _ = 1 + (2:ℤ)^(i+2) + Y * (2:ℤ)^(i+3) + V * (2:ℤ)^(i+4) := by rw [hY]
      have h_S_step : (∏ j ∈ Finset.range (2^(i+2)), (1 + 4 * b j)) = 1 + (2:ℤ)^(i+3) + (Y + V + (2:ℤ)^i + 2 * Y * (2:ℤ)^i + 4 * V * (2:ℤ)^i + 2 * Y * (2:ℤ)^i + 4 * Y^2 * (2:ℤ)^i + 8 * Y * V * (2:ℤ)^i) * (2:ℤ)^(i+4) := by
        have l3 := lemma3 (2^(i+1)) (2^(i+1))
        have h2 : (2:ℤ)^(i+2) = (2:ℤ)^i * 4 := by
          calc (2:ℤ)^(i+2) = (2:ℤ)^i * (2:ℤ)^2 := by rw [pow_add]
            _ = (2:ℤ)^i * 4 := by norm_num
        have h3 : (2:ℤ)^(i+3) = (2:ℤ)^i * 8 := by
          calc (2:ℤ)^(i+3) = (2:ℤ)^i * (2:ℤ)^3 := by rw [pow_add]
            _ = (2:ℤ)^i * 8 := by norm_num
        have h4 : (2:ℤ)^(i+4) = (2:ℤ)^i * 16 := by
          calc (2:ℤ)^(i+4) = (2:ℤ)^i * (2:ℤ)^4 := by rw [pow_add]
            _ = (2:ℤ)^i * 16 := by norm_num
        calc (∏ j ∈ Finset.range (2^(i+2)), (1 + 4 * b j)) = (∏ j ∈ Finset.range (2^(i+1) + 2^(i+1)), (1 + 4 * b j)) := by rw [←hw]
          _ = (∏ j ∈ Finset.range (2^(i+1)), (1 + 4 * b j)) * (∏ j ∈ Finset.range (2^(i+1)), (1 + 4 * b (2^(i+1) + j))) := by rw [l3]
          _ = (1 + (2:ℤ)^(i+2) + Y * (2:ℤ)^(i+3)) * (1 + (2:ℤ)^(i+2) + Y * (2:ℤ)^(i+3) + V * (2:ℤ)^(i+4)) := by rw [hY, eqS_from]
          _ = (1 + (2:ℤ)^i * 4 + Y * ((2:ℤ)^i * 8)) * (1 + (2:ℤ)^i * 4 + Y * ((2:ℤ)^i * 8) + V * ((2:ℤ)^i * 16)) := by rw [h2, h3, h4]
          _ = 1 + (2:ℤ)^i * 8 + (Y + V + (2:ℤ)^i + 2 * Y * (2:ℤ)^i + 4 * V * (2:ℤ)^i + 2 * Y * (2:ℤ)^i + 4 * Y^2 * (2:ℤ)^i + 8 * Y * V * (2:ℤ)^i) * ((2:ℤ)^i * 16) := by ring
          _ = 1 + (2:ℤ)^(i+3) + (Y + V + (2:ℤ)^i + 2 * Y * (2:ℤ)^i + 4 * V * (2:ℤ)^i + 2 * Y * (2:ℤ)^i + 4 * Y^2 * (2:ℤ)^i + 8 * Y * V * (2:ℤ)^i) * (2:ℤ)^(i+4) := by rw [←h3, ←h4]
      constructor
      .
        exact ⟨((2:ℤ)^i + 2 * (2:ℤ)^i * (Y + Z) + X + 2 * X * (2:ℤ)^i + 4 * X * (Y + Z) * (2:ℤ)^i), h_b_step⟩
      .
        exact ⟨(Y + V + (2:ℤ)^i + 2 * Y * (2:ℤ)^i + 4 * V * (2:ℤ)^i + 2 * Y * (2:ℤ)^i + 4 * Y^2 * (2:ℤ)^i + 8 * Y * V * (2:ℤ)^i), h_S_step⟩
  rcases joint_ih m with ⟨⟨X, hX⟩, ⟨Y, hY⟩⟩
  have hb_dvd : ((2:ℤ)^(m+3)) ∣ 2 * b (2^(m+1)) := by
    use 1 + 2 * X
    have eq_m3 : (2:ℤ)^(m+3) = (2:ℤ)^(m+2) * 2 := by
      have e : m+3 = m+2+1 := by omega
      calc (2:ℤ)^(m+3) = (2:ℤ)^(m+2+1) := by rw [e]
        _ = (2:ℤ)^(m+2) * 2 := by rw [pow_succ]
    calc 2 * b (2^(m+1)) = 2 * ((2:ℤ)^(m+2) + X * (2:ℤ)^(m+3)) := by rw [hX]
      _ = (2:ℤ)^(m+2) * 2 + 2 * X * (2:ℤ)^(m+3) := by ring
      _ = (2:ℤ)^(m+3) + 2 * X * (2:ℤ)^(m+3) := by rw [←eq_m3]
      _ = (2:ℤ)^(m+3) * (1 + 2 * X) := by ring
  rcases lemma2 (2^(m+1)) (2^(m+1)) ((2:ℤ)^(m+3)) hb_dvd with ⟨Z, hZ⟩
  have h_P_sub_1 : (∏ j ∈ Finset.range (2^(m+1)), (1 + 2 * b (2^(m+1) + j) + 2 * b j)) - 1 = (2:ℤ)^(m+2) + (Y + Z) * (2:ℤ)^(m+3) := by
    calc (∏ j ∈ Finset.range (2^(m+1)), (1 + 2 * b (2^(m+1) + j) + 2 * b j)) - 1 = (∏ j ∈ Finset.range (2^(m+1)), (1 + 4 * b j)) + Z * (2:ℤ)^(m+3) - 1 := by linarith [hZ]
      _ = 1 + (2:ℤ)^(m+2) + Y * (2:ℤ)^(m+3) + Z * (2:ℤ)^(m+3) - 1 := by rw [hY]
      _ = (2:ℤ)^(m+2) + (Y + Z) * (2:ℤ)^(m+3) := by ring
  have hw : 2^(m+1) + 2^(m+1) = 2^(m+2) := by
    have eq : 2^(m+1) + 2^(m+1) = 2^(m+1) * 2 := by ring
    have e_pow : m + 2 = m + 1 + 1 := by omega
    calc 2^(m+1) + 2^(m+1) = 2^(m+1) * 2 := eq
      _ = 2^(m+1+1) := (pow_succ 2 (m+1)).symm
      _ = 2^(m+2) := by rw [←e_pow]
  let W := Y + Z + X + 2 * X * (Y + Z)
  have h_gap_eval : b (2^(m+2)) - 2 * b (2^(m+1)) = (2:ℤ)^(2*m+4) * (1 + 2 * W) := by
    have l1 := lemma1 (2^(m+1)) (2^(m+1))
    have sub_eq : b (2^(m+1) + 2^(m+1)) - 2 * b (2^(m+1)) = b (2^(m+1)) * ((∏ j ∈ Finset.range (2^(m+1)), (1 + 2 * b (2^(m+1) + j) + 2 * b j)) - 1) := by
      calc b (2^(m+1) + 2^(m+1)) - 2 * b (2^(m+1)) = (b (2^(m+1) + 2^(m+1)) - b (2^(m+1))) - b (2^(m+1)) := by ring
        _ = b (2^(m+1)) * (∏ j ∈ Finset.range (2^(m+1)), (1 + 2 * b (2^(m+1) + j) + 2 * b j)) - b (2^(m+1)) := by rw [l1]
        _ = b (2^(m+1)) * ((∏ j ∈ Finset.range (2^(m+1)), (1 + 2 * b (2^(m+1) + j) + 2 * b j)) - 1) := by ring
    have h2 : (2:ℤ)^(m+2) = (2:ℤ)^m * 4 := by
      calc (2:ℤ)^(m+2) = (2:ℤ)^m * (2:ℤ)^2 := by rw [pow_add]
        _ = (2:ℤ)^m * 4 := by norm_num
    have h3 : (2:ℤ)^(m+3) = (2:ℤ)^m * 8 := by
      calc (2:ℤ)^(m+3) = (2:ℤ)^m * (2:ℤ)^3 := by rw [pow_add]
        _ = (2:ℤ)^m * 8 := by norm_num
    have h4 : (2:ℤ)^(2*m+4) = (2:ℤ)^(2*m) * 16 := by
      have e : 2*m+4 = 2*m + 4 := rfl
      calc (2:ℤ)^(2*m+4) = (2:ℤ)^(2*m) * (2:ℤ)^4 := by rw [e, pow_add]
        _ = (2:ℤ)^(2*m) * 16 := by norm_num
    have h5 : (2:ℤ)^(2*m+5) = (2:ℤ)^(2*m) * 32 := by
      have e : 2*m+5 = 2*m + 5 := rfl
      calc (2:ℤ)^(2*m+5) = (2:ℤ)^(2*m) * (2:ℤ)^5 := by rw [e, pow_add]
        _ = (2:ℤ)^(2*m) * 32 := by norm_num
    have hm : (2:ℤ)^m * (2:ℤ)^m = (2:ℤ)^(2*m) := by
      have em : m + m = 2*m := by omega
      rw [←pow_add, em]
    have hd : (2:ℤ)^(2*m+5) = (2:ℤ)^(2*m+4) * 2 := by
      have e : 2*m+5 = 2*m+4+1 := by omega
      calc (2:ℤ)^(2*m+5) = (2:ℤ)^(2*m+4+1) := by rw [e]
        _ = (2:ℤ)^(2*m+4) * 2 := by rw [pow_succ]
    calc b (2^(m+2)) - 2 * b (2^(m+1)) = b (2^(m+1) + 2^(m+1)) - 2 * b (2^(m+1)) := by rw [←hw]
      _ = b (2^(m+1)) * ((∏ j ∈ Finset.range (2^(m+1)), (1 + 2 * b (2^(m+1) + j) + 2 * b j)) - 1) := by rw [sub_eq]
      _ = ((2:ℤ)^(m+2) + X * (2:ℤ)^(m+3)) * ((2:ℤ)^(m+2) + (Y + Z) * (2:ℤ)^(m+3)) := by rw [hX, h_P_sub_1]
      _ = ((2:ℤ)^m * 4 + X * ((2:ℤ)^m * 8)) * ((2:ℤ)^m * 4 + (Y + Z) * ((2:ℤ)^m * 8)) := by rw [h2, h3]
      _ = (2:ℤ)^m * (2:ℤ)^m * 16 + W * ((2:ℤ)^m * (2:ℤ)^m * 32) := by ring
      _ = (2:ℤ)^(2*m) * 16 + W * ((2:ℤ)^(2*m) * 32) := by rw [hm]
      _ = (2:ℤ)^(2*m+4) + W * (2:ℤ)^(2*m+5) := by rw [←h4, ←h5]
      _ = (2:ℤ)^(2*m+4) * (1 + 2 * W) := by rw [hd]; ring
  have eq_k2 : 2 * (m + 1) + 2 = 2 * m + 4 := by omega
  have eq_k3 : 2 * (m + 1) + 3 = 2 * m + 5 := by omega
  constructor
  .
    rw [eq_k2]
    push_cast
    rw [h_gap_eval]
    exact dvd_mul_right _ _
  .
    rw [eq_k3]
    push_cast
    rw [h_gap_eval]
    intro h_div
    have h2 : (2:ℤ)^(2*m+5) = (2:ℤ)^(2*m+4) * 2 := by
      have e : 2*m+5 = 2*m+4+1 := by omega
      calc (2:ℤ)^(2*m+5) = (2:ℤ)^(2*m+4+1) := by rw [e]
        _ = (2:ℤ)^(2*m+4) * 2 := by rw [pow_succ]
    rw [h2] at h_div
    rcases h_div with ⟨c, hc_div⟩
    have hc_eq : (2:ℤ)^(2*m+4) * (1 + 2 * W) = (2:ℤ)^(2*m+4) * (2 * c) := by
      calc (2:ℤ)^(2*m+4) * (1 + 2 * W) = ((2:ℤ)^(2*m+4) * 2) * c := hc_div
        _ = (2:ℤ)^(2*m+4) * (2 * c) := by ring
    have h_pos : (2:ℤ)^(2*m+4) > 0 := by positivity
    have h_ne : (2:ℤ)^(2*m+4) ≠ 0 := by positivity
    have hc_cancel : 1 + 2 * W = 2 * c := mul_left_cancel₀ h_ne hc_eq
    omega

#print axioms putnam_2025_a6
