# per r: #circuits, min max-loss, and at each circuit's worst tie (first max): total kinds out/rd/X/cs/eq/nl
/^(held|sa)/ {
  match($0, /r=[0-9]+/); r = substr($0, RSTART+2, RLENGTH-2) + 0
  match($0, /max=[0-9]+/); m = substr($0, RSTART+4, RLENGTH-4) + 0
  match($0, /loss=\[[^]]*\]/); ls = substr($0, RSTART+6, RLENGTH-7); nl_ = split(ls, L, ", ")
  match($0, /kinds=\[.*\]$/); ks = substr($0, RSTART+8, RLENGTH-10); gsub(/\], \[/, "|", ks); split(ks, K, "|")
  wi = 1; for (i = 1; i <= nl_; i++) if (L[i] + 0 == m) { wi = i; break }
  split(K[wi], k, ", ")
  n[r]++; if (!(r in mn) || m < mn[r]) mn[r] = m
  if (m == 6) six[r]++; if (m <= 5) five[r]++
  for (t = 1; t <= 6; t++) tot[r, t] += k[t]
  if (k[2] >= 3) rd3[r]++
}
END { for (r in n) printf "r=%d circuits=%d minMax=%d max6=%d max<=5=%d worstTie[out rd X cs eq nl]=%d %d %d %d %d %d rd>=3:%d\n", r, n[r], mn[r], six[r]+0, five[r]+0, tot[r,1], tot[r,2], tot[r,3], tot[r,4], tot[r,5], tot[r,6], rd3[r]+0 }
