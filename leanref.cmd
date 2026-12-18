@echo off
setlocal
lake -d "%~dp0." exe leanref %*
exit /b %errorlevel%
