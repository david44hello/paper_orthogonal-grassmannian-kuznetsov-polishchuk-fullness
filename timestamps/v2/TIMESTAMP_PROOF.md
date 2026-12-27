# Cryptographic Timestamp Proof — paper_orthogonal-grassmannian-kuznetsov-polishchuk-fullness (v2)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_orthogonal-grassmannian-kuznetsov-polishchuk-fullness (v2)`
- **Proof Package Generated:** `2026-12-27 09:30:32 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `7c7d59fdd42ec80413a1875481b5fa6b10557cc357dbce947c308706724c94bb`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-27 09:30:26 UTC** (signed by DigiCert, serial `0xE485EF8A0C5F83BE4AC7621BC108658A`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-27 09:30 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `orthogonal_grassmannian_kuznetsov_polishchuk_fullness_v2.pdf` | 670,199 | `63a86252a8ce1e88d409db244a14dbd65acf72641ebceb1d5bc52a279a75365a` |
| `orthogonal_grassmannian_kuznetsov_polishchuk_fullness_v2.tex` | 153,070 | `31e13db15901753bc077ff0e7caa67a392fcac89ea0efdac820eba909c309d71` |
| `orthogonal_grassmannian_kuznetsov_polishchuk_fullness_v2_source.zip` | 40,147 | `af6966e15407108034b1eaed8bbed54df758d9335444f5cef369ca6da2f9e7e4` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `7c7d59fdd42ec80413a1875481b5fa6b10557cc357dbce947c308706724c94bb`) at **`2026-12-27 09:30:26 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `orthogonal_grassmannian_kuznetsov_polishchuk_fullness_v2.pdf.tsr` certifies `orthogonal_grassmannian_kuznetsov_polishchuk_fullness_v2.pdf` (SHA-256 `63a86252a8ce1e88d409db244a14dbd65acf72641ebceb1d5bc52a279a75365a`) at **`2026-12-27 09:30:26 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `7c7d59fdd42ec80413a1875481b5fa6b10557cc357dbce947c308706724c94bb`) — **Pending Bitcoin confirmation — submitted 2026-12-27 09:30 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `orthogonal_grassmannian_kuznetsov_polishchuk_fullness_v2.pdf.ots` certifies `orthogonal_grassmannian_kuznetsov_polishchuk_fullness_v2.pdf` (SHA-256 `63a86252a8ce1e88d409db244a14dbd65acf72641ebceb1d5bc52a279a75365a`) — **Pending Bitcoin confirmation — submitted 2026-12-27 09:30 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25680559
- **GitHub:** https://github.com/david44hello/paper_orthogonal-grassmannian-kuznetsov-polishchuk-fullness/tree/v2
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25680559`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_orthogonal-grassmannian-kuznetsov-polishchuk-fullness/tree/v2`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_orthogonal-grassmannian-kuznetsov-polishchuk-fullness`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_orthogonal-grassmannian-kuznetsov-polishchuk-fullness (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `orthogonal_grassmannian_kuznetsov_polishchuk_fullness_v2.pdf` and `orthogonal_grassmannian_kuznetsov_polishchuk_fullness_v2.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
